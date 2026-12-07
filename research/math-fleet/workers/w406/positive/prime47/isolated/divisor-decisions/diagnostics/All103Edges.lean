module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Card
public section
open Finset


namespace MathFleet.W406.CompactTail103

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 44 ∧ b = 103 ∧ c = 1 ∧ D = 2147483648 ∧ X = {19,31,43,47,103}) ∨
  (l = 43 ∧ b = 113 ∧ c = 0 ∧ D = 4294967296 ∧ X = {31,43,47,103,113}) ∨
  (l = 42 ∧ b = 127 ∧ c = 0 ∧ D = 549755813888 ∧ X = {31,43,47,103,113,127}) ∨
  (l = 43 ∧ b = 127 ∧ c = 1 ∧ D = 274877906944 ∧ X = {19,31,43,47,103,127}) ∨
  (l = 42 ∧ b = 151 ∧ c = 1 ∧ D = 2199023255552 ∧ X = {31,43,47,103,127,151}) ∨
  (l = 41 ∧ b = 191 ∧ c = 0 ∧ D = 140737488355328 ∧ X = {31,43,47,103,127,151,191}) ∨
  (l = 40 ∧ b = 751 ∧ c = 0 ∧ D = 2251799813685248 ∧ X = {31,43,103,127,151,191,751}) ∨
  (l = 41 ∧ b = 257 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,47,103,127,151,257}) ∨
  (l = 41 ∧ b = 281 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,43,103,127,151,281}) ∨
  (l = 41 ∧ b = 383 ∧ c = 0 ∧ D = 281474976710656 ∧ X = {31,43,47,103,127,151,383}) ∨
  (l = 42 ∧ b = 191 ∧ c = 0 ∧ D = 17592186044416 ∧ X = {19,31,43,47,103,127,191}) ∨
  (l = 43 ∧ b = 151 ∧ c = 1 ∧ D = 17179869184 ∧ X = {31,43,47,103,151})


private def sameState (l b c D : ℕ) (X : Finset ℕ)
    (l' b' c' D' : ℕ) (X' : Finset ℕ) :
    Decidable (l=l' ∧ b=b' ∧ c=c' ∧ D=D' ∧ X=X') := inferInstance

private def orChoice {p q : Prop} (hp : Decidable p) (hq : Decidable q) : Decidable (p ∨ q) :=
  match hp with
  | isTrue h => isTrue (Or.inl h)
  | isFalse h => match hq with
    | isTrue h' => isTrue (Or.inr h')
    | isFalse h' => isFalse (fun v => v.elim h h')

private def familyDecision (l b c D : ℕ) (X : Finset ℕ) : Decidable (family l b c D X) :=
  (orChoice (sameState l b c D X 44 103 1 2147483648 {19,31,43,47,103})
    (orChoice (sameState l b c D X 43 113 0 4294967296 {31,43,47,103,113})
    (orChoice (sameState l b c D X 42 127 0 549755813888 {31,43,47,103,113,127})
    (orChoice (sameState l b c D X 43 127 1 274877906944 {19,31,43,47,103,127})
    (orChoice (sameState l b c D X 42 151 1 2199023255552 {31,43,47,103,127,151})
    (orChoice (sameState l b c D X 41 191 0 140737488355328 {31,43,47,103,127,151,191})
    (orChoice (sameState l b c D X 40 751 0 2251799813685248 {31,43,103,127,151,191,751})
    (orChoice (sameState l b c D X 41 257 0 4398046511104 {31,47,103,127,151,257})
    (orChoice (sameState l b c D X 41 281 0 4398046511104 {31,43,103,127,151,281})
    (orChoice (sameState l b c D X 41 383 0 281474976710656 {31,43,47,103,127,151,383})
    (orChoice (sameState l b c D X 42 191 0 17592186044416 {19,31,43,47,103,127,191})
    (sameState l b c D X 43 151 1 17179869184 {31,43,47,103,151}))))))))))))



private abbrev slice (X : Finset ℕ) (P : Finset ℕ → Prop) (d : DecidablePred P) :=
  (X.powerset.filter (fun U => @decide (P U) (d U) = false)).card = 0



private abbrev entry (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1


private abbrev divisorBank : List ℕ := [3,5,7,11,13,17,19,23,31]
private abbrev composite (ds : List ℕ) (q : ℕ) : Bool :=
  ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)


private abbrev edgeEvidence (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ) (U : Finset ℕ) : Prop :=
  let y:=entry k j U
  1 ≤ k → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
  composite divisorBank y = true ∨ family l y (c-j) (D*2^k) (insert y (X \ U))


private def edgeEvidenceDecision (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ) (U : Finset ℕ) :
    Decidable (edgeEvidence l b c D X z k j U) := by
  let y := entry k j U
  letI : Decidable (family l y (c-j) (D*2^k) (insert y (X \ U))) :=
    familyDecision l y (c-j) (D*2^k) (insert y (X \ U))
  change Decidable (1 ≤ k → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    composite divisorBank y = true ∨ family l y (c-j) (D*2^k) (insert y (X \ U)))
  infer_instance



private abbrev xs0 : Finset ℕ := {19,31,43,47,103}

private abbrev xs1 : Finset ℕ := {31,43,47,103,113}

private abbrev xs2 : Finset ℕ := {31,43,47,103,113,127}

private abbrev xs3 : Finset ℕ := {19,31,43,47,103,127}

private abbrev xs4 : Finset ℕ := {31,43,47,103,127,151}

private abbrev xs5 : Finset ℕ := {31,43,47,103,127,151,191}

private abbrev xs6 : Finset ℕ := {31,43,103,127,151,191,751}

private abbrev xs7 : Finset ℕ := {31,47,103,127,151,257}

private abbrev xs8 : Finset ℕ := {31,43,103,127,151,281}

private abbrev xs9 : Finset ℕ := {31,43,47,103,127,151,383}

private abbrev xs10 : Finset ℕ := {19,31,43,47,103,127,191}

private abbrev xs11 : Finset ℕ := {31,43,47,103,151}

private noncomputable def cert0_edge_0_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 0 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 0 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_0_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 0 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 0 1)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_1_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 1 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 1 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_1_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 1 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 1 1)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_2_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 2 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 2 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_2_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 2 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 2 1)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_3_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 3 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 3 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_3_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 3 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 3 1)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_4_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 4 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 4 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_4_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 4 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 4 1)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_5_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 5 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 5 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_5_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 5 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 5 1)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_6_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 6 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 6 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_6_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 6 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 6 1)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_7_0 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 7 0) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 7 0)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_7_1 : PLift (slice xs0 (edgeEvidence 43 103 1 2147483648 xs0 152 7 1) (edgeEvidenceDecision 43 103 1 2147483648 xs0 152 7 1)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_0_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 0 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 0 0)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_1_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 1 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 1 0)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_2_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 2 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 2 0)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_3_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 3 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 3 0)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_4_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 4 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 4 0)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_5_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 5 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 5 0)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_6_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 6 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 6 0)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_7_0 : PLift (slice xs1 (edgeEvidence 42 113 0 4294967296 xs1 128 7 0) (edgeEvidenceDecision 42 113 0 4294967296 xs1 128 7 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_0_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 0 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 0 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_0_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 0 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 0 1)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_1_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 1 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 1 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_1_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 1 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 1 1)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_2_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 2 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 2 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_2_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 2 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 2 1)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_3_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 3 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 3 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_3_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 3 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 3 1)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_4_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 4 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 4 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_4_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 4 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 4 1)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_5_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 5 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 5 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_5_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 5 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 5 1)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_6_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 6 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 6 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_6_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 6 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 6 1)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_7_0 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 7 0) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 7 0)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_7_1 : PLift (slice xs3 (edgeEvidence 42 127 1 274877906944 xs3 192 7 1) (edgeEvidenceDecision 42 127 1 274877906944 xs3 192 7 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_0_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 0 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 0 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_0_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 0 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 0 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_1_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 1 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 1 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_1_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 1 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 1 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_2_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 2 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 2 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_2_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 2 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 2 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_3_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 3 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 3 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_3_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 3 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 3 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_4_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 4 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 4 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_4_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 4 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 4 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_5_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 5 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 5 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_5_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 5 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 5 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_6_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 6 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 6 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_6_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 6 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 6 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_7_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 7 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 7 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_7_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 7 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 7 1)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_8_0 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 8 0) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 8 0)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_8_1 : PLift (slice xs4 (edgeEvidence 41 151 1 2199023255552 xs4 384 8 1) (edgeEvidenceDecision 41 151 1 2199023255552 xs4 384 8 1)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_0_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 0 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 0 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_1_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 1 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 1 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_2_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 2 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 2 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_3_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 3 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 3 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_4_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 4 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 4 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_5_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 5 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 5 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_6_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 6 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 6 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_7_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 7 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 7 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_8_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 8 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 8 0)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_9_0 : PLift (slice xs5 (edgeEvidence 40 191 0 140737488355328 xs5 752 9 0) (edgeEvidenceDecision 40 191 0 140737488355328 xs5 752 9 0)) := ⟨by decide +kernel⟩

#print axioms cert0_edge_0_0

#print axioms cert0_edge_0_1

#print axioms cert0_edge_1_0

#print axioms cert0_edge_1_1

#print axioms cert0_edge_2_0

#print axioms cert0_edge_2_1

#print axioms cert0_edge_3_0

#print axioms cert0_edge_3_1

#print axioms cert0_edge_4_0

#print axioms cert0_edge_4_1

#print axioms cert0_edge_5_0

#print axioms cert0_edge_5_1

#print axioms cert0_edge_6_0

#print axioms cert0_edge_6_1

#print axioms cert0_edge_7_0

#print axioms cert0_edge_7_1

#print axioms cert1_edge_0_0

#print axioms cert1_edge_1_0

#print axioms cert1_edge_2_0

#print axioms cert1_edge_3_0

#print axioms cert1_edge_4_0

#print axioms cert1_edge_5_0

#print axioms cert1_edge_6_0

#print axioms cert1_edge_7_0

#print axioms cert3_edge_0_0

#print axioms cert3_edge_0_1

#print axioms cert3_edge_1_0

#print axioms cert3_edge_1_1

#print axioms cert3_edge_2_0

#print axioms cert3_edge_2_1

#print axioms cert3_edge_3_0

#print axioms cert3_edge_3_1

#print axioms cert3_edge_4_0

#print axioms cert3_edge_4_1

#print axioms cert3_edge_5_0

#print axioms cert3_edge_5_1

#print axioms cert3_edge_6_0

#print axioms cert3_edge_6_1

#print axioms cert3_edge_7_0

#print axioms cert3_edge_7_1

#print axioms cert4_edge_0_0

#print axioms cert4_edge_0_1

#print axioms cert4_edge_1_0

#print axioms cert4_edge_1_1

#print axioms cert4_edge_2_0

#print axioms cert4_edge_2_1

#print axioms cert4_edge_3_0

#print axioms cert4_edge_3_1

#print axioms cert4_edge_4_0

#print axioms cert4_edge_4_1

#print axioms cert4_edge_5_0

#print axioms cert4_edge_5_1

#print axioms cert4_edge_6_0

#print axioms cert4_edge_6_1

#print axioms cert4_edge_7_0

#print axioms cert4_edge_7_1

#print axioms cert4_edge_8_0

#print axioms cert4_edge_8_1

#print axioms cert5_edge_0_0

#print axioms cert5_edge_1_0

#print axioms cert5_edge_2_0

#print axioms cert5_edge_3_0

#print axioms cert5_edge_4_0

#print axioms cert5_edge_5_0

#print axioms cert5_edge_6_0

#print axioms cert5_edge_7_0

#print axioms cert5_edge_8_0

#print axioms cert5_edge_9_0

end MathFleet.W406.CompactTail103
