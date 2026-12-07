module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Cast.Order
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

private abbrev requiredRow (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   family l y (c-j.val) (D*2^k.val) (insert y (X \ U))



private abbrev slice (X : Finset ℕ) (P : Finset ℕ → Prop) (d : DecidablePred P) :=
  (X.powerset.filter (fun U => @decide (P U) (d U) = false)).card = 0

private theorem ofSlice (X : Finset ℕ) (P : Finset ℕ → Prop) (d : DecidablePred P)
    (passed : slice X P d) : ∀ U ∈ X.powerset, P U := by
  intro U member
  have ht : @decide (P U) (d U) = true := by
    cases h : @decide (P U) (d U) with
    | true => rfl
    | false =>
      have hit : U ∈ X.powerset.filter (fun u => @decide (P u) (d u) = false) :=
        Finset.mem_filter.mpr ⟨member,h⟩
      exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,hit⟩)) passed)
  exact @of_decide_eq_true _ (d U) ht

private abbrev entry (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
private abbrev specialCase (b z H j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry 1 j U
  1 ≤ j → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime
private abbrev priceCase (z H : ℕ) (cost : ℕ → ℚ) (rate : ℚ) (k j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry k j U
  1 ≤ k → z ≤ q → q ≤ H → q.Prime → j≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j:ℚ)*rate+∑f∈U,cost f
private abbrev edgeCase (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ) (U : Finset ℕ) : Prop :=
  let y:=entry k j U
  1 ≤ k → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
    family l y (c-j) (D*2^k) (insert y (X \ U))


private abbrev divisorBank : List ℕ := [3,5,7,11,13,17,19,23,31]
private abbrev composite (ds : List ℕ) (q : ℕ) : Bool :=
  ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)
private theorem soundFactor {ds : List ℕ} {q : ℕ} (h : composite ds q = true) : ¬q.Prime := by
  change (ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)) = true at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true hd
  intro prime
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero divides
  rcases (Nat.dvd_prime prime).1 hdq with h | h <;> omega

private abbrev specialEvidence (b z H j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry 1 j U
  1 ≤ j → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152≠1
private abbrev priceEvidence (z H : ℕ) (cost : ℕ → ℚ) (rate : ℚ) (k j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry k j U
  1 ≤ k → z ≤ q → q ≤ H → j≠0 ∨ U.Nonempty →
  composite divisorBank q = true ∨ 2/((q:ℚ)-1) ≤ (j:ℚ)*rate+∑f∈U,cost f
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

private theorem specialSlice (X : Finset ℕ) (b z H j : ℕ)
    (h : slice X (specialEvidence b z H j) (fun _ => inferInstance)) :
    ∀ U∈X.powerset, specialCase b z H j U := by
  intro U member
  have check := ofSlice _ _ _ h U member
  dsimp only [specialCase,specialEvidence] at check ⊢
  intro hj lo hi residue
  exact (check hj lo hi residue).elim

private theorem priceSlice (X : Finset ℕ) (z H : ℕ) (cost : ℕ → ℚ) (rate : ℚ) (k j : ℕ)
    (h : slice X (priceEvidence z H cost rate k j) (fun _ => inferInstance)) :
    ∀ U∈X.powerset, priceCase z H cost rate k j U := by
  intro U member
  have check := ofSlice _ _ _ h U member
  dsimp only [priceCase,priceEvidence] at check ⊢
  intro hk lo hi prime used
  rcases check hk lo hi used with bad | paid
  · exact (soundFactor bad prime).elim
  · exact paid

private theorem edgeSlice (S : Finset ℕ) (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ)
    (h : slice S (edgeEvidence l b c D X z k j) (edgeEvidenceDecision l b c D X z k j)) :
    ∀ U∈S.powerset, edgeCase l b c D X z k j U := by
  intro U member
  have check := ofSlice _ _ _ h U member
  dsimp only [edgeCase,edgeEvidence] at check ⊢
  intro hk lo hi prime excluded
  rcases check hk lo hi excluded with bad | inside
  · exact (soundFactor bad prime).elim
  · exact inside

private theorem mersenneOf (z e : ℕ) (h : ∀ k : Fin e, let q := 2^k.val-1
    q < z ∨ composite divisorBank q = true ∨ q∈({23,137,547}:Finset ℕ)) :
    ∀ k : Fin e, let q := 2^k.val-1
    q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ) := by
  intro k
  rcases h k with small | bad | exception
  · exact Or.inl small
  · exact Or.inr (Or.inl (soundFactor bad))
  · exact Or.inr (Or.inr exception)


example (l b c D z k j : ℕ) (X U : Finset ℕ) :
    Decidable (edgeEvidence l b c D X z k j U) :=
  edgeEvidenceDecision l b c D X z k j U

#print axioms edgeSlice
#print axioms priceSlice
#print axioms mersenneOf
end MathFleet.W406.CompactTail103
