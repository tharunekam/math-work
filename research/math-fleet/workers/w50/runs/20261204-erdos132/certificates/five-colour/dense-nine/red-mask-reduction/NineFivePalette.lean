import NineClassifiedDistances

namespace Erdos132.NineFivePalette

open Finset Erdos132.PlanarGram Erdos132.PatternRestriction
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable abbrev spectrum := NineTenReduction.spectrum

/-- Any nine-site counterexample to the sharp bound has exactly two
exceptional lengths and three ordinary lengths. All exceptions together
account for at most six of the 36 unordered pairs. -/
theorem budget (classify : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : A.card=9) (bad : (rareDistances A).card<3) :
    (spectrum A).card=5 ∧ (rareDistances A).card=2 ∧
    ((spectrum A) \ rareDistances A).card=3 ∧
    (∀ d∈(spectrum A) \ rareDistances A,10≤pairMultiplicity A d) ∧
    (∑ d∈rareDistances A,pairMultiplicity A d)≤6 := by
  classical
  let D := spectrum A
  let R := rareDistances A
  have freq := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change D.card < R.card+A.card/2 at freq
  have five : 5≤D.card := by
    by_contra! small
    exact (Nat.not_le_of_lt bad) (NineClassifiedDistances.few classify A size (by omega)).1
  change R.card<3 at bad
  have cd : D.card=5 := by omega
  have cr : R.card=2 := by omega
  have sub : R⊆D := fun _ h => (mem_filter.mp h).1
  have cf : (D \ R).card=3 := by rw [card_sdiff_of_subset sub,cd,cr]
  have lower (d : ℝ) (h : d∈D \ R) : 10≤pairMultiplicity A d := by
    obtain ⟨mem,absent⟩ := mem_sdiff.mp h
    by_contra! small
    apply absent
    exact mem_filter.mpr ⟨mem,CollinearRare.realized_pos mem,by omega⟩
  have ordinary : 30≤∑ d∈D \ R,pairMultiplicity A d := by
    calc
      30 = ∑ _d∈D \ R,10 := by simp [cf]
      _ ≤ _ := sum_le_sum lower
  let raw (d : ℝ) := (A.offDiag.filter (fun t => dist t.1 t.2=d)).card
  have rawTotal : (∑ d∈D,raw d)=72 := by
    calc
      _ = A.offDiag.card := by
        symm
        apply card_eq_sum_card_fiberwise
        exact fun p hp => mem_image_of_mem _ hp
      _ = 72 := by rw [offDiag_card,size]
  have total : 2*(∑ d∈D,pairMultiplicity A d)≤72 := by
    rw [Finset.mul_sum,←rawTotal]
    apply sum_le_sum
    intro d _
    change 2*(raw d/2)≤raw d
    omega
  have split := sum_sdiff sub (f:=fun d => pairMultiplicity A d)
  exact ⟨cd,cr,cf,lower,by omega⟩

/-- The enumeration receives the actual three frequent and two exceptional
distances in its designated slots. Its multiplicity counts and its squared
distance realizability use the very same site numbering and palette. -/
theorem encoding (classify : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : A.card=9) (bad : (rareDistances A).card<3) :
    ∃ (p : Fin 9 ≃ A) (length : Fin 5 → ℝ) (c : Colouring 9 5),
      Function.Injective length ∧
      (∀ i, length i∈spectrum A) ∧
      (∀ i j, i≠j → dist (p i).val (p j).val=length (label c i j)) ∧
      Realizable c ∧
      (∀ i, pairMultiplicity A (length i)=
        Fintype.card {t : Fin 9 × Fin 9 // t.1≠t.2 ∧ label c t.1 t.2=i}/2) ∧
      (∀ i : Fin 5,i.val<3 → 10≤pairMultiplicity A (length i)) ∧
      pairMultiplicity A (length 3)+pairMultiplicity A (length 4)≤6 := by
  classical
  obtain ⟨_,rSize,fSize,ordinary,rareBudget⟩ := budget classify A size bad
  let R := rareDistances A
  let F := spectrum A \ R
  have sub : R⊆spectrum A := fun _ h => (mem_filter.mp h).1
  let f : Fin 3 ≃ F := (Finset.equivFinOfCardEq fSize).symm
  let r : Fin 2 ≃ R := (Finset.equivFinOfCardEq rSize).symm
  let L (i : Fin 5) : ℝ := if h : i.val<3 then (f ⟨i.val,h⟩).val
    else (r ⟨i.val-3,by omega⟩).val
  have Lmem (i : Fin 5) : L i∈spectrum A := by
    unfold L
    split
    · exact (mem_sdiff.mp (f _).property).1
    · exact sub (r _).property
  have Linj : Function.Injective L := by
    intro i j eq
    by_cases a : i.val<3 <;> by_cases b : j.val<3
    · simp only [L,dif_pos a,dif_pos b] at eq
      exact Fin.ext (congrArg Fin.val (f.injective (Subtype.ext eq)))
    · simp only [L,dif_pos a,dif_neg b] at eq
      exact False.elim ((mem_sdiff.mp (f ⟨i.val,a⟩).property).2 (eq.symm ▸ (r _).property))
    · simp only [L,dif_neg a,dif_pos b] at eq
      exact False.elim ((mem_sdiff.mp (f ⟨j.val,b⟩).property).2 (eq ▸ (r _).property))
    · simp only [L,dif_neg a,dif_neg b] at eq
      have h := congrArg Fin.val (r.injective (Subtype.ext eq))
      change i.val-3=j.val-3 at h
      exact Fin.ext (by omega)
  have onto (d : ℝ) (mem : d∈spectrum A) : ∃i,L i=d := by
    by_cases hit : d∈R
    · let j := r.symm ⟨d,hit⟩
      let i : Fin 5 := ⟨j.val+3,by omega⟩
      have upper : ¬i.val<3 := by change ¬j.val+3<3; omega
      refine ⟨i,?_⟩
      rw [show L i = (r j).val by simp [L,upper,i]]
      exact congrArg Subtype.val (r.apply_symm_apply ⟨d,hit⟩)
    · let j := f.symm ⟨d,mem_sdiff.mpr ⟨mem,hit⟩⟩
      let i : Fin 5 := ⟨j.val,by omega⟩
      refine ⟨i,?_⟩
      rw [show L i = (f j).val by simp [L,i,j.isLt]]
      exact congrArg Subtype.val (f.apply_symm_apply _)
  let p : Fin 9 ≃ A := (Finset.equivFinOfCardEq size).symm
  have pinj : Function.Injective (fun i => (p i).val) := Subtype.val_injective.comp p.injective
  have lengthOf (i j : Fin 9) (ne : i≠j) : ∃t,L t=dist (p i).val (p j).val :=
    onto _ (mem_image.mpr ⟨((p i).val,(p j).val),mem_offDiag.mpr
      ⟨(p i).property,(p j).property,pinj.ne ne⟩,rfl⟩)
  let c : Colouring 9 5 := fun i j => if h : i≠j then (lengthOf i j h).choose else 0
  have rawEdge (i j : Fin 9) (ne : i≠j) : L (c i j)=dist (p i).val (p j).val := by
    simpa only [c,dif_pos ne] using (lengthOf i j ne).choose_spec
  have nonneg (i : Fin 5) : 0≤L i := by
    obtain ⟨⟨u,v⟩,_,eq⟩ := mem_image.mp (Lmem i)
    exact eq ▸ dist_nonneg
  have squared : Function.Injective (fun i : Fin 5 => (L i)^2) :=
    fun i j eq => Linj ((sq_eq_sq₀ (nonneg i) (nonneg j)).mp eq)
  have edge (i j : Fin 9) (h : i<j) : sqDist (p i).val (p j).val=(L (c i j))^2 :=
    congrArg (fun x : ℝ => x^2) (rawEdge i j h.ne).symm
  have labels (i j : Fin 9) (ne : i≠j) : dist (p i).val (p j).val = L (label c i j) := by
    rcases lt_or_gt_of_ne ne with h|h
    · simpa only [label,min_eq_left h.le,max_eq_right h.le] using (rawEdge i j ne).symm
    · simpa only [label,min_eq_right h.le,max_eq_left h.le,dist_comm (p j).val (p i).val]
        using (rawEdge j i ne.symm).symm
  have lm3 : L 3∈R := by simpa [L] using (r 0).property
  have lm4 : L 4∈R := by simpa [L] using (r 1).property
  have diff : L 3≠L 4 := Linj.ne (by decide)
  have both : R={L 3,L 4} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro lm3 lm4
    · change R.card≤_
      have rc : R.card=2 := rSize
      simp [rc,diff]
  refine ⟨p,L,c,Linj,Lmem,labels,⟨fun i => (p i).val,fun i => (L i)^2,pinj,squared,edge⟩,?_,?_,?_⟩
  · intro i
    exact PatternMultiplicity.pair_count A p c _ squared edge (nonneg i) rfl
  · intro i h
    apply ordinary
    simpa only [L,dif_pos h] using (f ⟨i.val,h⟩).property
  · change (∑ d∈R,pairMultiplicity A d)≤6 at rareBudget
    simpa [both,diff] using rareBudget

end Erdos132.NineFivePalette

#print axioms Erdos132.NineFivePalette.budget
#print axioms Erdos132.NineFivePalette.encoding
