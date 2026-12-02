package at.forsyte.apalache.tla.bmcmt

import at.forsyte.apalache.io.config.SMTEncoding
import at.forsyte.apalache.tla.bmcmt.types._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.typecomp._
import at.forsyte.apalache.tla.types.tla

trait TestSymbStateRewriterQuantMemo extends RewriterBase {
  // Big ground set (50 elements) used to force memo sharing across forall copies.
  private def bigGroundSet(start: Int): TBuilderInstruction = {
    tla.enumSet((start until (start + 50)).map(i => tla.int(i)): _*)
  }

  test("""\A x \in {1,2,3}: x \in {1,2,3} \/ x \in <Big> ~~> holds (memo tautology)""") { rewriterType: SMTEncoding =>
    val set123 = tla.enumSet(tla.int(1), tla.int(2), tla.int(3))
    val big = bigGroundSet(5) // 5..54, excludes 1,2,3
    val ex = tla.forall(intName("x"), set123, tla.or(tla.in(intName("x"), set123), tla.in(intName("x"), big)))
    val state = new SymbState(ex, arena, Binding())
    val rewriter = create(rewriterType)
    val nextState = rewriter.rewriteUntilDone(state)
    assert(solverContext.sat())
    rewriter.push()
    solverContext.assertGroundExpr(nextState.ex)
    assert(solverContext.sat())
    rewriter.pop()
    solverContext.assertGroundExpr(tla.not(tla.unchecked(nextState.ex)))
    assertUnsatOrExplain()
  }

  test("""\A x \in {1,2,4}: x \in {1,2,3} \/ x \in <Big> ~~> violated (memo must not mask)""") {
    rewriterType: SMTEncoding =>
      val set124 = tla.enumSet(tla.int(1), tla.int(2), tla.int(4))
      val set123 = tla.enumSet(tla.int(1), tla.int(2), tla.int(3))
      val big = bigGroundSet(5) // excludes 4
      val ex = tla.forall(intName("x"), set124, tla.or(tla.in(intName("x"), set123), tla.in(intName("x"), big)))
      val state = new SymbState(ex, arena, Binding())
      val rewriter = create(rewriterType)
      val nextState = rewriter.rewriteUntilDone(state)
      assert(solverContext.sat())
      rewriter.push()
      solverContext.assertGroundExpr(nextState.ex)
      assertUnsatOrExplain()
      rewriter.pop()
      solverContext.assertGroundExpr(tla.not(tla.unchecked(nextState.ex)))
      assert(solverContext.sat())
  }

  // Differential: a ground fold shared via the quant memo must denote the same set
  // as a freshly evaluated fold.
  test("""testSharedFoldEqualsFreshEvaluation""") { rewriterType: SMTEncoding =>
    val elems = tla.enumSet(tla.int(1), tla.int(2), tla.int(3))
    val letEx = tla.lambda("U", tla.cup(tla.name("p", SetT1(IntT1)), tla.enumSet(tla.name("q", IntT1))),
        tla.param("p", SetT1(IntT1)), tla.param("q", IntT1))
    val foldEx: TlaEx = tla.foldSet(letEx, tla.emptySet(IntT1), elems)

    val rewriter = create(rewriterType)
    rewriter.pushQuantMemo("x")
    val r1 = rewriter.rewriteUntilDone(new SymbState(foldEx, arena, Binding()))
    val cell1 = r1.asCell
    val r2 = rewriter.rewriteUntilDone(new SymbState(foldEx, r1.arena, Binding()))
    val cell2 = r2.asCell
    // sharing must actually happen on the second evaluation
    assert(cell1 == cell2)
    rewriter.popQuantMemo()

    val r3 = rewriter.rewriteUntilDone(new SymbState(foldEx, r2.arena, Binding()))
    val cell3 = r3.asCell
    // a frame-less evaluation is a distinct cell
    assert(cell3 != cell1)

    val eq13 = rewriter.rewriteUntilDone(new SymbState(tla.eql(cell1.toBuilder, cell3.toBuilder), r3.arena, Binding()))
    rewriter.push()
    solverContext.assertGroundExpr(eq13.ex)
    assert(solverContext.sat())
    rewriter.pop()

    rewriter.push()
    solverContext.assertGroundExpr(tla.not(tla.unchecked(eq13.ex)))
    assertUnsatOrExplain()
    rewriter.pop()
  }

  // Differential: shared fold cell must agree with an independently constructed enumSet.
  test("""testSharedSetMatchesExplicitConstruction""") { rewriterType: SMTEncoding =>
    val elems = tla.enumSet(tla.int(1), tla.int(2), tla.int(3))
    val letEx = tla.lambda("U", tla.cup(tla.name("p", SetT1(IntT1)), tla.enumSet(tla.name("q", IntT1))),
        tla.param("p", SetT1(IntT1)), tla.param("q", IntT1))
    val foldEx: TlaEx = tla.foldSet(letEx, tla.emptySet(IntT1), elems)
    val explicitSet: TlaEx = tla.enumSet(tla.int(1), tla.int(2), tla.int(3))

    val rewriter = create(rewriterType)
    rewriter.pushQuantMemo("x")
    val rShared = rewriter.rewriteUntilDone(new SymbState(foldEx, arena, Binding()))
    val sharedCell = rShared.asCell
    val rShared2 = rewriter.rewriteUntilDone(new SymbState(foldEx, rShared.arena, Binding()))
    assert(rShared2.asCell == sharedCell)
    rewriter.popQuantMemo()

    val rExplicit = rewriter.rewriteUntilDone(new SymbState(explicitSet, rShared2.arena, Binding()))
    val explicitCell = rExplicit.asCell

    val eqSE = rewriter.rewriteUntilDone(new SymbState(tla.eql(sharedCell.toBuilder, explicitCell.toBuilder),
            rExplicit.arena, Binding()))
    rewriter.push()
    solverContext.assertGroundExpr(eqSE.ex)
    assert(solverContext.sat())
    rewriter.pop()

    rewriter.push()
    solverContext.assertGroundExpr(tla.not(tla.unchecked(eqSE.ex)))
    assertUnsatOrExplain()
    rewriter.pop()
  }

  // Differential: downstream membership encoding must read shared cells correctly.
  test("""testDownstreamMembershipAgrees""") { rewriterType: SMTEncoding =>
    val elems = tla.enumSet(tla.int(1), tla.int(2), tla.int(3))
    val letEx = tla.lambda("U", tla.cup(tla.name("p", SetT1(IntT1)), tla.enumSet(tla.name("q", IntT1))),
        tla.param("p", SetT1(IntT1)), tla.param("q", IntT1))
    val foldEx: TlaEx = tla.foldSet(letEx, tla.emptySet(IntT1), elems)

    val rewriter = create(rewriterType)
    rewriter.pushQuantMemo("x")
    val rShared = rewriter.rewriteUntilDone(new SymbState(foldEx, arena, Binding()))
    val sharedCell = rShared.asCell
    val rShared2 = rewriter.rewriteUntilDone(new SymbState(foldEx, rShared.arena, Binding()))
    assert(rShared2.asCell == sharedCell)
    rewriter.popQuantMemo()

    val rFresh = rewriter.rewriteUntilDone(new SymbState(foldEx, rShared2.arena, Binding()))
    val freshCell = rFresh.asCell

    // member present in both (rewrite membership first; assertGroundExpr on a raw
    // tla.in over a cell is rejected by preprocessing)
    val baseArena = rFresh.arena
    val memShared =
      rewriter.rewriteUntilDone(new SymbState(tla.in(tla.int(1), sharedCell.toBuilder), baseArena, Binding()))
    rewriter.push()
    solverContext.assertGroundExpr(memShared.ex)
    assert(solverContext.sat())
    rewriter.pop()

    val memFresh =
      rewriter.rewriteUntilDone(new SymbState(tla.in(tla.int(1), freshCell.toBuilder), memShared.arena, Binding()))
    rewriter.push()
    solverContext.assertGroundExpr(memFresh.ex)
    assert(solverContext.sat())
    rewriter.pop()

    // non-member absent
    val memAbsent =
      rewriter.rewriteUntilDone(new SymbState(tla.in(tla.int(99), sharedCell.toBuilder), memFresh.arena, Binding()))
    rewriter.push()
    solverContext.assertGroundExpr(memAbsent.ex)
    assertUnsatOrExplain()
    rewriter.pop()
  }

  // The memo key is (expression, typeTag): case-class == ignores the implicit tag, so
  // two structurally identical empty sets with different inferred element types collide
  // unless the tag is part of the key.
  test("""testMemoDistinguishesTypes""") { rewriterType: SMTEncoding =>
    val e1: TlaEx = tla.emptySet(IntT1)
    val e2: TlaEx = tla.emptySet(StrT1)
    // collision premise: same structure, different type tag
    assert(e1 == e2)
    assert(e1.typeTag != e2.typeTag)

    val rewriter = create(rewriterType)
    rewriter.pushQuantMemo("x")
    try {
      val r1 = rewriter.rewriteUntilDone(new SymbState(e1, arena, Binding()))
      val r2 = rewriter.rewriteUntilDone(new SymbState(e2, r1.arena, Binding()))
      assert(r1.asCell.cellType == CellTFrom(SetT1(IntT1)))
      assert(r2.asCell.cellType == CellTFrom(SetT1(StrT1)))
    } finally {
      rewriter.popQuantMemo()
    }
  }
}
