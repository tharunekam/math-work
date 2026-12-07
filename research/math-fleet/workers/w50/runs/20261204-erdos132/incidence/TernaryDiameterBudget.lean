import DyadicRare
import EisensteinTernary

namespace Erdos132.TernaryDiameterBudget

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical BigOperators

theorem cut_count {ι : Type*} (A : Finset Plane) (group : Plane → ι) (bit : Plane → Bool)
    (d : ℝ) (pos : 0 < d)
    (upper : ∀ x ∈ A, ∀ y ∈ A, group x=group y → bit x≠bit y → dist x y≤d)
    (internal : ∀ x ∈ A, ∀ y ∈ A, dist x y=d → group x=group y) :
    ((A.offDiag.filter (fun p => dist p.1 p.2=d)).filter (fun p => bit p.1≠bit p.2)).card ≤ 2*A.card := by
  classical
  let C (i : ι) := A.filter (fun x => group x=i)
  let I := A.image group
  let E := (A.offDiag.filter (fun p => dist p.1 p.2=d)).filter (fun p => bit p.1≠bit p.2)
  have bound (i : ι) : (E.filter (fun e => group e.1=i)).card ≤ 2*(C i).card := by
    apply le_trans _ (BichromaticDiameter.bichromatic_edges (C i) bit d pos ?_)
    · apply card_le_card
      rintro ⟨x,y⟩ hm
      obtain ⟨hE,hi⟩ := mem_filter.mp hm
      obtain ⟨hbase,ne⟩ := mem_filter.mp hE
      obtain ⟨hA,hd⟩ := mem_filter.mp hbase
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hA
      have eq := internal x hx y hy hd
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨hx,hi⟩,
        mem_filter.mpr ⟨hy,eq.symm.trans hi⟩,hne⟩,ne,hd⟩
    · intro x hx y hy ne
      obtain ⟨hxa,hxi⟩ := mem_filter.mp hx
      obtain ⟨hya,hyi⟩ := mem_filter.mp hy
      exact upper x hxa y hya (hxi.trans hyi.symm) ne
  have classes : A.card = ∑ i ∈ I, (C i).card := card_eq_sum_card_image group A
  have total : E.card ≤ 2*A.card := calc
    E.card = ∑ i ∈ I, (E.filter (fun e => group e.1=i)).card :=
      card_eq_sum_card_fiberwise (fun e he =>
        mem_image_of_mem group (mem_offDiag.mp (mem_filter.mp (mem_filter.mp he).1).1).1)
    _ ≤ ∑ i ∈ I, 2*(C i).card := sum_le_sum (fun i _ => bound i)
    _ = 2*∑ i ∈ I, (C i).card := by rw [mul_sum]
    _ = 2*A.card := by rw [← classes]
  exact total


/-- Each extremal ordered pair crosses exactly two of the three cuts that
isolate one child. Every cut obeys the planar bichromatic diameter bound. -/
theorem ternary_bound {ι : Type*} (A : Finset Plane) (group : Plane → ι) (colour : Plane → Fin 3)
    (d : ℝ) (pos : 0<d)
    (upper : ∀ x ∈ A, ∀ y ∈ A, group x=group y → colour x≠colour y → dist x y≤d)
    (internal : ∀ x ∈ A, ∀ y ∈ A, dist x y=d → group x=group y ∧ colour x≠colour y) :
    2 * pairMultiplicity A d ≤ 3 * A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  let bit (i : Fin 3) (x : Plane) := decide (colour x = i)
  have single (i : Fin 3) :
      (E.filter (fun e => bit i e.1 ≠ bit i e.2)).card ≤ 2*A.card := by
    apply cut_count A group (bit i) d pos
    · intro x hx y hy same cut
      exact upper x hx y hy same (fun eq => cut (by simp [bit,eq]))
    · exact fun x hx y hy eq => (internal x hx y hy eq).1
  have fact (x y : Fin 3) (different : x≠y) :
      (∑ i : Fin 3, (if decide (x=i) ≠ decide (y=i) then 1 else 0 : ℕ)) = 2 := by
    revert different
    fin_cases x <;> fin_cases y <;> decide
  have hits (e : Plane × Plane) (he : e ∈ E) :
      (∑ i : Fin 3, (if bit i e.1 ≠ bit i e.2 then 1 else 0 : ℕ)) = 2 := by
    obtain ⟨p,eq⟩ := mem_filter.mp he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp p
    exact fact _ _ (internal e.1 hx e.2 hy eq).2
  have all : 2*E.card ≤ 3*(2*A.card) := calc
    2*E.card = ∑ _e ∈ E, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ E, ∑ i : Fin 3, (if bit i e.1 ≠ bit i e.2 then 1 else 0 : ℕ) :=
      sum_congr rfl fun e he => (hits e he).symm
    _ = ∑ i : Fin 3, (E.filter (fun e => bit i e.1 ≠ bit i e.2)).card := by
      rw [sum_comm]
      simp only [Finset.card_filter]
    _ ≤ ∑ _i : Fin 3, 2*A.card := sum_le_sum fun i _ => single i
    _ = 3*(2*A.card) := by simp
  change 2*(E.card/2) ≤ 3*A.card
  omega

/-- Realized lengths whose multiplicity among unordered pairs is at most 3n/2. -/
noncomputable def threeHalves (A : Finset Plane) : Finset ℝ :=
  (A.offDiag.image (fun p => dist p.1 p.2)).filter
    (fun r => 0 < pairMultiplicity A r ∧ 2*pairMultiplicity A r ≤ 3*A.card)

theorem grade_count {τ ι : Type*} (A : Finset Plane)
    (label : ℝ → τ) (group : τ → Plane → ι) (bit : τ → Plane → Fin 3)
    (model : ∀ x ∈ A, ∀ y ∈ A, x≠y → ∀ t,
      label (dist x y)=t ↔ group t x=group t y ∧ bit t x≠bit t y) :
    A.card ≤ 3^((A.offDiag.image (fun p => dist p.1 p.2)).image label).card := by
  classical
  let D := A.offDiag.image fun p => dist p.1 p.2
  let J := D.image label
  let code (x : Plane) : (t : J) → Fin 3 := fun t => bit t.1 x
  have inj : Set.InjOn code (A : Set Plane) := by
    intro x hx y hy eq
    by_contra ne
    have hd : dist x y ∈ D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
    let t : J := ⟨label (dist x y),mem_image_of_mem label hd⟩
    exact ((model x hx y hy ne t.1).mp rfl).2 (congrFun eq t)
  have cube : A.card ≤ 3^J.card := by
    have h : A.card ≤ (univ : Finset ((t : J) → Fin 3)).card :=
      card_le_card_of_injOn code (fun _ _ => mem_univ _) inj
    simpa using h
  exact cube

theorem card_le_three_pow {τ ι : Type*} (A : Finset Plane)
    (label : ℝ → τ) (group : τ → Plane → ι) (bit : τ → Plane → Fin 3)
    (model : ∀ x ∈ A, ∀ y ∈ A, x≠y → ∀ t,
      label (dist x y)=t ↔ group t x=group t y ∧ bit t x≠bit t y) :
    A.card ≤ 3^(threeHalves A).card := by
  classical
  let D := A.offDiag.image fun p => dist p.1 p.2
  let J := D.image label
  have cube := grade_count A label group bit model
  have lift (t : τ) (ht : t ∈ J) : ∃ d ∈ threeHalves A, label d=t := by
    let S := D.filter fun d => label d=t
    obtain ⟨d₀,hd₀,he₀⟩ := mem_image.mp ht
    have hs : S.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,he₀⟩⟩
    let d := S.max' hs
    have hm := mem_filter.mp (max'_mem S hs)
    have hd : d ∈ D := hm.1
    have eq : label d=t := hm.2
    have realized := Erdos132.CollinearRare.realized_pos hd
    have pos : 0 < d := by
      obtain ⟨⟨x,y⟩,hp,heq⟩ := mem_image.mp hd
      change dist x y=d at heq
      rw [←heq]
      exact dist_pos.mpr (mem_offDiag.mp hp).2.2
    have upper (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (grp : group t x=group t y) (diff : bit t x≠bit t y) : dist x y ≤ d := by
      have ne : x≠y := fun e => diff (congrArg (bit t) e)
      apply le_max' S
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩,
        (model x hx y hy ne t).mpr ⟨grp,diff⟩⟩
    have internal (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
        (heq : dist x y=d) : group t x=group t y ∧ bit t x≠bit t y := by
      have ne : x≠y := dist_pos.mp (by rwa [heq])
      exact (model x hx y hy ne t).mp ((congrArg label heq).trans eq)
    exact ⟨d,mem_filter.mpr ⟨hd,realized,ternary_bound A (group t) (bit t) d pos upper internal⟩,eq⟩
  have sub : J ⊆ (threeHalves A).image label := by
    intro t ht
    obtain ⟨d,hd,eq⟩ := lift t ht
    exact mem_image.mpr ⟨d,hd,eq⟩
  have count := (card_le_card sub).trans card_image_le
  exact cube.trans (Nat.pow_le_pow_right (by decide) count)



/-- With the usual threshold n, a grade maximum is globally rare whenever in
every parent block its extremal colour pairs share one of the three children.
All three children may be occupied in the block. -/
theorem star_maximum {ι : Type*} (A : Finset Plane) (group : Plane → ι)
    (colour : Plane → Fin 3) (hub : ι → Fin 3) (d : ℝ) (pos : 0<d)
    (upper : ∀ x ∈ A, ∀ y ∈ A, group x=group y → colour x≠colour y → dist x y≤d)
    (internal : ∀ x ∈ A, ∀ y ∈ A, dist x y=d → group x=group y ∧ colour x≠colour y)
    (star : ∀ x ∈ A, ∀ y ∈ A, dist x y=d →
      colour x=hub (group x) ∨ colour y=hub (group y)) : pairMultiplicity A d ≤ A.card := by
  classical
  let bit (x : Plane) := decide (colour x=hub (group x))
  apply DyadicRare.block_bound A group bit d pos
  · intro x hx y hy same cut
    exact upper x hx y hy same (fun eq => cut (by simp [bit,eq,same]))
  · intro x hx y hy eq
    obtain ⟨same,neq⟩ := internal x hx y hy eq
    refine ⟨same,?_⟩
    rcases star x hx y hy eq with left | right
    · have other : colour y≠hub (group y) := fun h => neq (left.trans ((congrArg hub same).trans h.symm))
      simp [bit,left,other]
    · have other : colour x≠hub (group x) := fun h => neq (h.trans ((congrArg hub same).trans right.symm))
      simp [bit,right,other]

/-- A bounded number of grades with fully triangular extremal colour pairs
allows logarithmically many rare distances at the exact original threshold. -/
theorem card_le_rare_and_exceptions {τ ι : Type*} (A : Finset Plane) (label : ℝ → τ)
    (group : τ → Plane → ι) (colour : τ → Plane → Fin 3) (bad : Finset τ)
    (model : ∀ x ∈ A, ∀ y ∈ A, x≠y → ∀ t,
      label (dist x y)=t ↔ group t x=group t y ∧ colour t x≠colour t y)
    (stars : ∀ t ∉ bad, ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), label d=t →
      (∀ r ∈ A.offDiag.image (fun p => dist p.1 p.2), label r=t → r≤d) →
      ∃ hub : ι → Fin 3, ∀ x ∈ A, ∀ y ∈ A, dist x y=d →
        colour t x=hub (group t x) ∨ colour t y=hub (group t y)) :
    A.card ≤ 3^((OMA.S_erdos_132.rareDistances A).card+bad.card) := by
  classical
  let D := A.offDiag.image fun p => dist p.1 p.2
  let J := D.image label
  let R := OMA.S_erdos_132.rareDistances A
  have sub : J ⊆ R.image label ∪ bad := by
    intro t ht
    by_cases hb : t ∈ bad
    · exact mem_union_right _ hb
    apply mem_union_left
    obtain ⟨d₀,hd₀,e₀⟩ := mem_image.mp ht
    let S := D.filter (fun r => label r=t)
    have hs : S.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,e₀⟩⟩
    let d := S.max' hs
    obtain ⟨hd,et⟩ := mem_filter.mp (max'_mem S hs)
    have greatest (r : ℝ) (hr : r∈D) (eq : label r=t) : r≤d :=
      le_max' S r (mem_filter.mpr ⟨hr,eq⟩)
    obtain ⟨hub,star⟩ := stars t hb d hd et greatest
    have pos : 0<d := by
      obtain ⟨⟨x,y⟩,p,e⟩ := mem_image.mp hd
      change dist x y=d at e
      exact e ▸ dist_pos.mpr (mem_offDiag.mp p).2.2
    have bound := star_maximum A (group t) (colour t) hub d pos (by
      intro x hx y hy same diff
      have ne : x≠y := fun eq => diff (congrArg (colour t) eq)
      exact greatest _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩)
        ((model x hx y hy ne t).mpr ⟨same,diff⟩)) (by
      intro x hx y hy eq
      have ne : x≠y := dist_pos.mp (by rwa [eq])
      exact (model x hx y hy ne t).mp ((congrArg label eq).trans et)) star
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,bound⟩,et⟩
  have count : J.card ≤ R.card+bad.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  exact (grade_count A label group colour model).trans (Nat.pow_le_pow_right (by decide) count)

/-- With no height hypothesis, at least log base three of the site count
lengths in an Eisenstein configuration occur on at most 3n/2 unordered pairs. -/
theorem eisenstein (A : Finset Plane) (site : Plane → EisensteinTernary.Site) (square : ℝ → ℤ)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, x≠y → EisensteinTernary.normSq (site x) (site y) ≠ 0)
    (metric : ∀ x ∈ A, ∀ y ∈ A, square (dist x y) = EisensteinTernary.normSq (site x) (site y)) :
    A.card ≤ 3^(threeHalves A).card := by
  let colour (k : ℕ) (x : Plane) : Fin 3 := ⟨(EisensteinTernary.tritAt k (site x)).toNat,
    by have := EisensteinTernary.trit_range k (site x); omega⟩
  apply card_le_three_pow A (fun d => EisensteinTernary.grade (square d))
    (fun k x => EisensteinTernary.address k (site x)) colour
  intro x hx y hy ne k
  rw [metric x hx y hy,EisensteinTernary.grade_iff k (site x) (site y) (distinct x hx y hy ne)]
  apply and_congr_right
  intro _
  constructor
  · intro h same
    have val := congrArg Fin.val same
    change (EisensteinTernary.tritAt k (site x)).toNat = (EisensteinTernary.tritAt k (site y)).toNat at val
    have tx := EisensteinTernary.trit_range k (site x)
    have ty := EisensteinTernary.trit_range k (site y)
    exact h (by omega)
  · intro h same
    apply h
    apply Fin.ext
    simp [colour,same]

end Erdos132.TernaryDiameterBudget
#print axioms Erdos132.TernaryDiameterBudget.cut_count
#print axioms Erdos132.TernaryDiameterBudget.ternary_bound
#print axioms Erdos132.TernaryDiameterBudget.card_le_three_pow
#print axioms Erdos132.TernaryDiameterBudget.eisenstein
#print axioms Erdos132.TernaryDiameterBudget.star_maximum
#print axioms Erdos132.TernaryDiameterBudget.card_le_rare_and_exceptions
