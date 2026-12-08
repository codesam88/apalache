---- MODULE FoldSetOverFoldSet ----
(* Reproducer: ApaFoldSet over a set cell that is itself fold-built evaluates
   to the wrong set, so membership queries against it are decided incorrectly.

   ITEMSIZE_VALUES is element-wise {0..6} (IT0 holds, IT7 violates), built by a
   fold over a symbolic accumulator. M(isz) is the two album records with the
   given itemSize. The album universe ISZ folds M over ITEMSIZE_VALUES with an
   operator that ignores its accumulator, so ISZ must equal M(6).

   Control: the identical fold over the concrete range 0..6 is correct.       *)
EXTENDS Apalache, Integers, FiniteSets

VARIABLE
\* @type: Int;
v

\* @type: (Set(Int), Int) => Set(Int);
L15(acc2, s) == {(s + y) : y \in 0..2} \union acc2

\* @type: (Set(Int), Int) => Set(Int);
L16(acc, id) == acc \union ApaFoldSet(L15, {}, acc)

\* @type: Set(Int);
ITEMSIZE_VALUES == ApaFoldSet(L16, {0}, 1..3)

\* @type: (Int) => Set({ kind: Str, itemSize: Int, hasShareList: Bool });
M(isz) ==
  LET L18(accB, hs) ==
        {[kind |-> "album", itemSize |-> isz, hasShareList |-> h] : h \in {TRUE, FALSE}}
  IN ApaFoldSet(L18, {}, {TRUE, FALSE})

\* @type: (Set({ kind: Str, itemSize: Int, hasShareList: Bool }), Int) => Set({ kind: Str, itemSize: Int, hasShareList: Bool });
L19(accS, isz) == M(isz)

\* @type: Set({ kind: Str, itemSize: Int, hasShareList: Bool });
ISZ == ApaFoldSet(L19, {}, ITEMSIZE_VALUES)

\* @type: Set({ kind: Str, itemSize: Int, hasShareList: Bool });
ISZc == ApaFoldSet(L19, {}, 0..6)

Init == v = 0
Next == UNCHANGED v

R6 == [kind |-> "album", itemSize |-> 6, hasShareList |-> TRUE]

IT0 == 0 \in ITEMSIZE_VALUES
IT7 == 7 \in ITEMSIZE_VALUES
IM6 == R6 \in M(6)
ISR6c == R6 \in ISZc
ISZceq == ISZc = M(6)
ISR6 == R6 \in ISZ
ISZeq == ISZ = M(6)
====
