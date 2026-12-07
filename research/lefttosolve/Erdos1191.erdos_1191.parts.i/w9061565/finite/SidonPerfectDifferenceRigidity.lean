import SidonInsertion

namespace SidonPerfectDifferenceRigidity

open SidonInsertion (Row Valid)
open scoped BigOperators

/-- Old summands b which participate in a collision x+a=b+c. -/
def partners (S : Set ℕ) (x : ℕ) : Set ℕ :=
  {b | b ∈ S ∧ ∃ a ∈ S, ∃ c ∈ S, x+a = b+c}

private noncomputable def selectRow (p : Row → Prop) : Row := by
  classical
  exact if h : ∃ r, p r then Classical.choose h else ⟨0,0,0⟩

private theorem selectRow_spec {p : Row → Prop} (h : ∃ r, p r) : p (selectRow p) := by
  classical
  simpa [selectRow, h] using Classical.choose_spec h

/-- If finitely many deletions suffice to insert x, at most four old summands
per deletion can participate in a regular insertion collision. -/
theorem finite_partner_bound {S : Set ℕ} (sid : IsSidon S) {x : ℕ} (hx : x ∉ S)
    (D : Finset ℕ) (restored : IsSidon (insert x (S \ (D : Set ℕ)))) :
    ∃ B : Finset ℕ, partners S x ⊆ (B : Set ℕ) ∧ B.card ≤ 4*D.card := by
  classical
  let C (m : ℕ) := selectRow (fun r => Valid S x r ∧ r.a = m)
  let P (m : ℕ) := selectRow (fun r => Valid S x r ∧ (r.b = m ∨ r.c = m))
  let V (m : ℕ) : Finset Row := {C m, P m}
  let R := D.biUnion V
  let B := R.image Row.b ∪ R.image Row.c
  have capture (r : Row) (hr : Valid S x r) : r ∈ R := by
    obtain ⟨m, hm, inc⟩ := SidonInsertion.deletion_meets_row hx D restored hr
    apply Finset.mem_biUnion.mpr
    refine ⟨m, hm, ?_⟩
    rcases inc with h | h
    · have hC : Valid S x (C m) ∧ (C m).a = m :=
        selectRow_spec (p := fun e => Valid S x e ∧ e.a = m) ⟨r, hr, h⟩
      have eq := SidonInsertion.singleton_rows_eq sid hr hC.1 (h.trans hC.2.symm)
      exact Finset.mem_insert.mpr (Or.inl eq)
    · have hP : Valid S x (P m) ∧ ((P m).b = m ∨ (P m).c = m) :=
        selectRow_spec (p := fun e => Valid S x e ∧ (e.b = m ∨ e.c = m)) ⟨r, hr, h⟩
      have hmS : m ∈ S := by
        rcases h with hb | hc
        · exact hb ▸ hr.2.1
        · exact hc ▸ hr.2.2.1
      have eq := SidonInsertion.partner_rows_eq sid hx hmS hr hP.1 h hP.2
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr eq))
  have hs : partners S x ⊆ (B : Set ℕ) := by
    rintro y ⟨hy, a, ha, c, hc, eqn⟩
    rcases le_total y c with h | h
    · let r : Row := ⟨a,y,c⟩
      have hr : Valid S x r := ⟨ha,hy,hc,h,eqn⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Row.b (capture r hr))
    · let r : Row := ⟨a,c,y⟩
      have hr : Valid S x r := ⟨ha,hc,hy,h,show x+a = c+y from by omega⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem Row.c (capture r hr))
  have countR : R.card ≤ D.card*2 := by
    calc
      _ ≤ ∑ m ∈ D, (V m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ D, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro m _
        by_cases he : C m = P m <;> simp [V, he]
      _ = _ := by simp
  have countB : B.card ≤ R.card + R.card :=
    (Finset.card_union_le (R.image Row.b) (R.image Row.c)).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  exact ⟨B, hs, by omega⟩

/-- Every strictly positive integer occurs as a positive difference. -/
def CompleteDifferences (S : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ u ∈ S, ∃ v ∈ S, v = u+d

theorem all_old_marks_are_partners {S : Set ℕ} (complete : CompleteDifferences S)
    {x : ℕ} (hx : x ∉ S) : S ⊆ partners S x := by
  intro b hb
  refine ⟨hb, ?_⟩
  have hne : x ≠ b := by intro h; exact hx (h ▸ hb)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨u, hu, v, hv, eqn⟩ := complete (b-x) (by omega)
    exact ⟨v,hv,u,hu,by omega⟩
  · obtain ⟨u, hu, v, hv, eqn⟩ := complete (x-b) (by omega)
    exact ⟨u,hu,v,hv,by omega⟩

/-- A new point cannot be added to an infinite perfect difference set after
any finite number of old deletions. -/
theorem no_finite_repair {S : Set ℕ} (sid : IsSidon S) (inf : S.Infinite)
    (complete : CompleteDifferences S) {x : ℕ} (hx : x ∉ S) (D : Finset ℕ) :
    ¬ IsSidon (insert x (S \ (D : Set ℕ))) := by
  intro restored
  obtain ⟨B, sub, _⟩ := finite_partner_bound sid hx D restored
  exact inf (B.finite_toSet.subset ((all_old_marks_are_partners complete hx).trans sub))

/-- Any Sidon set containing all but finitely many elements of an infinite
perfect difference set is a subset of the original set. -/
theorem cofinite_rigidity {S T : Set ℕ} (sid : IsSidon S) (inf : S.Infinite)
    (complete : CompleteDifferences S) (other : IsSidon T) (missing : (S \ T).Finite) :
    T ⊆ S := by
  classical
  intro x hxT
  by_contra hx
  let D := missing.toFinset
  apply no_finite_repair sid inf complete hx D
  have sub : insert x (S \ (D : Set ℕ)) ⊆ T := by
    intro v hv
    rcases hv with h | h
    · exact h.symm ▸ hxT
    · by_contra hn
      apply h.2
      exact missing.mem_toFinset.mpr ⟨h.1,hn⟩
  exact fun a ha b hb c hc d hd eqn => other a (sub ha) b (sub hb) c (sub hc) d (sub hd) eqn

end SidonPerfectDifferenceRigidity
