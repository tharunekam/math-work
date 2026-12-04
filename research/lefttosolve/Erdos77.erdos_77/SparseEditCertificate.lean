import SingleFlip

namespace Erdos77SparseEditCertificate

/-- A uniform upper bound for a finite union of bounded sets. -/
theorem card_biUnion_le_mul {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (f : A → Finset B) (b : ℕ)
    (hf : ∀ x ∈ S, (f x).card ≤ b) :
    (S.biUnion f).card ≤ S.card*b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert.mpr (Or.inr hx)))
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    calc
      (f a ∪ S.biUnion f).card ≤ (f a).card + (S.biUnion f).card :=
        Finset.card_union_le _ _
      _ ≤ b + S.card*b := Nat.add_le_add h1 h2
      _ = (S.card+1)*b := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Reach every node of the bounded witness-guided search tree.
The start node is included; each step adds a coordinate from its witness. -/
def reachableFrom {U : Type*} [DecidableEq U]
    (W : Finset U → Finset U) (n : ℕ) (S : Finset U) :
    Finset (Finset U) :=
  match n with
  | 0 => {S}
  | n+1 => insert S ((W S).biUnion (fun x => reachableFrom W n (insert x S)))

theorem reachable_card_le {U : Type*} [DecidableEq U]
    (W : Finset U → Finset U) (b n : ℕ) (S : Finset U)
    (hW : ∀ T, (W T).card ≤ b) :
    (reachableFrom W n S).card ≤ (b+1)^n := by
  induction n generalizing S with
  | zero => simp [reachableFrom]
  | succ n ih =>
    let f : U → Finset (Finset U) := fun x => reachableFrom W n (insert x S)
    have hU := card_biUnion_le_mul (W S) f ((b+1)^n) (fun x _ => ih (insert x S))
    have hU' : ((W S).biUnion f).card ≤ b*(b+1)^n :=
      hU.trans (Nat.mul_le_mul_right _ (hW S))
    have hp0 : 0 < (b+1)^n := by positivity
    have hp : 1 ≤ (b+1)^n := by omega
    change (insert S ((W S).biUnion f)).card ≤ (b+1)^(n+1)
    calc
      (insert S ((W S).biUnion f)).card ≤ ((W S).biUnion f).card+1 :=
        Finset.card_insert_le _ _
      _ ≤ b*(b+1)^n+1 := Nat.add_le_add_right hU' _
      _ ≤ b*(b+1)^n+(b+1)^n := Nat.add_le_add_left hp _
      _ = (b+1)*(b+1)^n := by rw [Nat.add_mul, Nat.one_mul]
      _ = (b+1)^(n+1) := by rw [pow_succ, Nat.mul_comm]

/-- Follow a witness-guided path using only coordinates of a fixed final
edit set, until the witness is unchanged by all remaining edits. -/
theorem find_stable_support {U : Type*} [DecidableEq U]
    (W : Finset U → Finset U) (n : ℕ) (S F : Finset U)
    (hsub : S ⊆ F) (hrem : (F \ S).card ≤ n) :
    ∃ T ∈ reachableFrom W n S, T ⊆ F ∧ Disjoint (W T) (F \ T) := by
  induction n generalizing S with
  | zero =>
    have hz : F \ S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
    refine ⟨S, by simp [reachableFrom], hsub, ?_⟩
    rw [hz]
    simp
  | succ n ih =>
    by_cases hd : Disjoint (W S) (F \ S)
    · exact ⟨S, by simp [reachableFrom], hsub, hd⟩
    · have hex : ∃ x ∈ W S, x ∈ F \ S := by
        by_contra! hn
        exact hd (Finset.disjoint_left.mpr hn)
      obtain ⟨x,hxW,hxD⟩ := hex
      have hxF := (Finset.mem_sdiff.mp hxD).1
      have hsub' : insert x S ⊆ F := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxF
        · exact hsub hy
      have heq : F \ insert x S = (F \ S).erase x := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hrem' : (F \ insert x S).card ≤ n := by
        rw [heq, Finset.card_erase_of_mem hxD]
        omega
      obtain ⟨T,hT,hsubT,hdT⟩ := ih (insert x S) hsub' hrem'
      refine ⟨T, ?_, hsubT, hdT⟩
      change T ∈ insert S ((W S).biUnion (fun x => reachableFrom W n (insert x S)))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨x,hxW,hT⟩))

/-- Small-support certificate for all final edit sets of bounded size.
The support map can be arbitrary. The selected witness has support in C
and its bits agree at the selected partial and final edit sets. -/
theorem bounded_support_certificate {U : Type*} [DecidableEq U]
    (W : Finset U → Finset U) (b D : ℕ)
    (hW : ∀ S, (W S).card ≤ b) :
    ∃ C : Finset U, C.card ≤ (b+1)^D*b ∧
      ∀ F : Finset U, F.card ≤ D →
        ∃ S ⊆ F, W S ⊆ C ∧ Disjoint (W S) (F \ S) := by
  let R := reachableFrom W D ∅
  let C := R.biUnion W
  have hC := card_biUnion_le_mul R W b (fun S _ => hW S)
  have hR := reachable_card_le W b D (∅ : Finset U) hW
  refine ⟨C, hC.trans (Nat.mul_le_mul_right b hR), ?_⟩
  intro F hF
  have hrem : (F \ (∅ : Finset U)).card ≤ D := by simpa using hF
  obtain ⟨S,hS,hsub,hd⟩ := find_stable_support W D ∅ F (by simp) hrem
  refine ⟨S,hsub,?_,hd⟩
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨S,hS,hx⟩


/-- Uniform witness support for a finite, predetermined family of row centers.
No probabilistic independence of the witness maps is required. -/
theorem family_support_certificate {I U : Type*} [DecidableEq I] [DecidableEq U]
    (P : Finset I) (W : I → Finset U → Finset U) (b D : ℕ)
    (hW : ∀ i S, (W i S).card ≤ b) :
    ∃ C : Finset U, C.card ≤ P.card * ((b+1)^D*b) ∧
      ∀ i ∈ P, ∀ F : Finset U, F.card ≤ D →
        ∃ S ⊆ F, W i S ⊆ C ∧ Disjoint (W i S) (F \ S) := by
  classical
  let cert : I → Finset U := fun i =>
    Classical.choose (bounded_support_certificate (W i) b D (hW i))
  have hcert (i : I) :
      (cert i).card ≤ (b+1)^D*b ∧
        ∀ F : Finset U, F.card ≤ D →
          ∃ S ⊆ F, W i S ⊆ cert i ∧ Disjoint (W i S) (F \ S) :=
    Classical.choose_spec (bounded_support_certificate (W i) b D (hW i))
  refine ⟨P.biUnion cert, card_biUnion_le_mul P cert _ (fun i _ => (hcert i).1), ?_⟩
  intro i hi F hF
  obtain ⟨S,hS,hws,hd⟩ := (hcert i).2 F hF
  refine ⟨S,hS,?_,hd⟩
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i,hi,hws hx⟩

#print axioms family_support_certificate
#print axioms card_biUnion_le_mul
#print axioms reachable_card_le
#print axioms find_stable_support
#print axioms bounded_support_certificate

end Erdos77SparseEditCertificate
