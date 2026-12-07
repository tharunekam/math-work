import RamifiedGradeBlocks
import DyadicRare
import CongruenceDiameter

namespace Erdos132.BinaryValuationLevels
open Finset Erdos132.PlanarGram RamifiedLeadingNorm RamifiedGradeBlocks
open OMA.S_erdos_132 (rareDistances)
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

/-- Conjugation may act nontrivially on the residue field. The norm still
determines the level of the first nonzero digit, even when it does not
determine that digit itself. -/
theorem norm_leading (rho : R →+* F) (pi unit : R)
    (sigma : R →+* R) (uniformizer : sigma pi=pi*unit)
    (un : rho unit≠0) (preserves : ∀ a, rho a≠0 → rho (sigma a)≠0)
    {x : R} {k : ℕ} {d : F} (dn : d≠0)
    (h : Leading rho pi x k d) :
    ∃ e : F, e≠0 ∧ Leading rho pi (x*sigma x) (k+k) e := by
  obtain ⟨u,hu,ru⟩ := h
  have nz : rho u≠0 := by rwa [ru]
  refine ⟨(rho unit)^k*rho u*rho (sigma u),
    mul_ne_zero (mul_ne_zero (pow_ne_zero k un) nz) (preserves u nz),
    unit^k*u*sigma u,?_,?_⟩
  · rw [hu,map_mul,map_pow,uniformizer,mul_pow,pow_add]
    ring
  · simp only [map_mul,map_pow]

noncomputable def normLevel (rho : R →+* F) (pi q : R) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ d : F, d≠0 ∧ Leading rho pi q (k+k) d
    then h.choose else 0

theorem level_of_leading (rho : R →+* F) (pi q : R) (pn : pi≠0)
    (pz : rho pi=0) (k : ℕ) (d : F) (dn : d≠0)
    (hk : Leading rho pi q (k+k) d) : normLevel rho pi q=k := by
  classical
  let h : ∃ j : ℕ, ∃ f : F, f≠0 ∧ Leading rho pi q (j+j) f := ⟨k,d,dn,hk⟩
  unfold normLevel
  rw [dif_pos h]
  obtain ⟨f,fn,hf⟩ := h.choose_spec
  have eq := (RamifiedLeadingNorm.unique rho pi pn pz fn dn hf hk).1
  omega

theorem first_level_iff (rho : R →+* F) (pi unit : R)
    (sigma : R →+* R) (uniformizer : sigma pi=pi*unit)
    (pn : pi≠0) (pz : rho pi=0) (un : rho unit≠0)
    (preserves : ∀ a, rho a≠0 → rho (sigma a)≠0)
    (complete : LeadingComplete rho pi) (x y : R) (ne : x≠y) (k : ℕ) :
    normLevel rho pi ((x-y)*sigma (x-y))=k ↔
      Prefix pi k x=Prefix pi k y ∧ digit rho pi k x≠digit rho pi k y := by
  constructor
  · intro h
    obtain ⟨a,d,dn,ha⟩ := complete (x-y) (sub_ne_zero.mpr ne)
    obtain ⟨e,en,he⟩ := norm_leading rho pi unit sigma uniformizer un preserves dn ha
    have aa := level_of_leading rho pi _ pn pz a e en he
    have ak : a=k := aa.symm.trans h
    subst a
    obtain ⟨prefix,delta⟩ := (leading_digit_iff rho pi pn k x y d).mp ha
    have dn' : digit rho pi k x-digit rho pi k y≠0 := by rwa [delta]
    exact ⟨prefix,sub_ne_zero.mp dn'⟩
  · rintro ⟨prefix,diff⟩
    have h := (leading_digit_iff rho pi pn k x y
      (digit rho pi k x-digit rho pi k y)).mpr ⟨prefix,rfl⟩
    obtain ⟨e,en,he⟩ := norm_leading rho pi unit sigma uniformizer un preserves
      (sub_ne_zero.mpr diff) h
    exact level_of_leading rho pi _ pn pz k e en he

theorem earlier_digit (rho : R →+* F) (pi : R) (pn : pi≠0) (pz : rho pi=0)
    (x y : R) (a k : ℕ) (lt : a<k)
    (same : Prefix pi k x=Prefix pi k y) : digit rho pi a x=digit rho pi a y := by
  have h := lower pi (show a+1≤k by omega) ((prefix_iff pi k x y).mp same)
  obtain ⟨u,hu⟩ := h
  have lead : Leading rho pi (x-y) a 0 := by
    refine ⟨pi*u,?_,?_⟩
    · rw [hu,pow_succ,mul_assoc]
    · simp [map_mul,pz]
  exact sub_eq_zero.mp ((leading_digit_iff rho pi pn a x y 0).mp lead).2

theorem level_ge_iff (rho : R →+* F) (pi unit : R)
    (sigma : R →+* R) (uniformizer : sigma pi=pi*unit)
    (pn : pi≠0) (pz : rho pi=0) (un : rho unit≠0)
    (preserves : ∀ a, rho a≠0 → rho (sigma a)≠0)
    (complete : LeadingComplete rho pi) (x y : R) (ne : x≠y) (k : ℕ) :
    k≤normLevel rho pi ((x-y)*sigma (x-y)) ↔ Prefix pi k x=Prefix pi k y := by
  let a := normLevel rho pi ((x-y)*sigma (x-y))
  have model := (first_level_iff rho pi unit sigma uniformizer pn pz un preserves
    complete x y ne a).mp rfl
  change k≤a ↔ _
  constructor
  · intro h
    exact (prefix_iff pi k x y).mpr (lower pi h ((prefix_iff pi a x y).mp model.1))
  · intro same
    by_contra! bad
    exact model.2 (earlier_digit rho pi pn pz x y a k bad same)

/-- The geometric maximum of any one realized bipartite-block grade is
rare, without requiring other grades to be bipartite. -/
theorem rare_binary_grade {P : Type*} (A : Finset Plane) (grade : ℝ → ℕ)
    (group : Plane → P) (bit : Plane → Bool) (k : ℕ)
    (model : ∀ x ∈ A, ∀ y ∈ A, x≠y →
      (grade (dist x y)=k ↔ group x=group y ∧ bit x≠bit y))
    (realized : ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ grade (dist x y)=k) :
    ∃ d ∈ rareDistances A, grade d=k := by
  classical
  let D := A.offDiag.image fun p => dist p.1 p.2
  let S := D.filter fun d => grade d=k
  obtain ⟨x,hx,y,hy,ne,hk⟩ := realized
  have hs : S.Nonempty := ⟨dist x y,mem_filter.mpr
    ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩,hk⟩⟩
  let d := S.max' hs
  have hm := mem_filter.mp (max'_mem S hs)
  have hd : d∈D := hm.1
  have eq : grade d=k := hm.2
  have pos : 0<d := by
    obtain ⟨⟨a,b⟩,hab,heq⟩ := mem_image.mp hd
    change dist a b=d at heq
    rw [←heq]
    exact dist_pos.mpr (mem_offDiag.mp hab).2.2
  have upper (a : Plane) (ha : a∈A) (b : Plane) (hb : b∈A)
      (grp : group a=group b) (diff : bit a≠bit b) : dist a b≤d := by
    have ab : a≠b := fun h => diff (congrArg bit h)
    apply le_max' S
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ab⟩,rfl⟩,
      (model a ha b hb ab).mpr ⟨grp,diff⟩⟩
  have internal (a : Plane) (ha : a∈A) (b : Plane) (hb : b∈A)
      (heq : dist a b=d) : group a=group b ∧ bit a≠bit b := by
    have ab : a≠b := dist_pos.mp (by rwa [heq])
    exact (model a ha b hb ab).mp ((congrArg grade heq).trans eq)
  exact ⟨d,mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Erdos132.DyadicRare.block_bound A group bit d pos upper internal⟩,eq⟩

/-- At any fixed level, it suffices that each occupied parent have at
most two children. Different parents may have different child digits. -/
theorem rare_at_binary_norm_level (A : Finset Plane)
    (rho : R →+* F) (pi unit : R) (sigma : R →+* R)
    (uniformizer : sigma pi=pi*unit) (pn : pi≠0) (pz : rho pi=0) (un : rho unit≠0)
    (preserves : ∀ a, rho a≠0 → rho (sigma a)≠0)
    (complete : LeadingComplete rho pi) (z : Plane → R)
    (inj : Set.InjOn z (A : Set Plane)) (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A, score (dist x y)=(z x-z y)*sigma (z x-z y))
    (k : ℕ) (pivot : Set R → F)
    (binary : ∀ x ∈ A, ∀ y ∈ A, Prefix pi k (z x)=Prefix pi k (z y) →
      digit rho pi k (z x)≠digit rho pi k (z y) →
      digit rho pi k (z x)=pivot (Prefix pi k (z x)) ∨
      digit rho pi k (z y)=pivot (Prefix pi k (z y)))
    (realized : ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ normLevel rho pi (score (dist x y))=k) :
    ∃ d ∈ rareDistances A, normLevel rho pi (score d)=k := by
  classical
  let group (x : Plane) := Prefix pi k (z x)
  let bit (x : Plane) := decide (digit rho pi k (z x)=pivot (group x))
  apply rare_binary_grade A (fun d => normLevel rho pi (score d)) group bit k _ realized
  intro x hx y hy ne
  have sep : z x≠z y := fun e => ne (inj hx hy e)
  rw [scores x hx y hy,first_level_iff rho pi unit sigma uniformizer pn pz un preserves
    complete (z x) (z y) sep k]
  change group x=group y ∧ digit rho pi k (z x)≠digit rho pi k (z y) ↔
    group x=group y ∧ bit x≠bit y
  constructor
  · rintro ⟨same,diff⟩
    have h := binary x hx y hy same diff
    refine ⟨same,?_⟩
    rcases h with h|h
    · have hy' : digit rho pi k (z y)≠pivot (group y) := by
        intro e
        apply diff
        exact h.trans ((congrArg pivot same).trans e.symm)
      simp [bit,h,hy']
    · have hx' : digit rho pi k (z x)≠pivot (group x) := by
        intro e
        apply diff
        exact e.trans ((congrArg pivot same).trans h.symm)
      simp [bit,h,hx']
  · rintro ⟨same,diff⟩
    refine ⟨same,?_⟩
    intro eq
    apply diff
    simp only [bit,eq,same]

/-- The deepest realized level is rare without any branching bound. -/
theorem rare_at_terminal_norm_level (A : Finset Plane)
    (rho : R →+* F) (pi unit : R) (sigma : R →+* R)
    (uniformizer : sigma pi=pi*unit) (pn : pi≠0) (pz : rho pi=0) (un : rho unit≠0)
    (preserves : ∀ a, rho a≠0 → rho (sigma a)≠0)
    (complete : LeadingComplete rho pi) (z : Plane → R)
    (inj : Set.InjOn z (A : Set Plane)) (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A, score (dist x y)=(z x-z y)*sigma (z x-z y))
    (k : ℕ)
    (maximal : ∀ x ∈ A, ∀ y ∈ A, x≠y → normLevel rho pi (score (dist x y))≤k)
    (realized : ∃ x ∈ A, ∃ y ∈ A, x≠y ∧ normLevel rho pi (score (dist x y))=k) :
    ∃ d ∈ rareDistances A, normLevel rho pi (score d)=k := by
  let tag (x : Plane) := Prefix pi k (z x)
  have detect (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      normLevel rho pi (score (dist x y))=k ↔ tag x=tag y := by
    have sep : z x≠z y := fun e => ne (inj hx hy e)
    have bound := maximal x hx y hy ne
    rw [scores x hx y hy] at bound ⊢
    change normLevel rho pi ((z x-z y)*sigma (z x-z y))=k ↔ _
    rw [←level_ge_iff rho pi unit sigma uniformizer pn pz un preserves
      complete (z x) (z y) sep k]
    omega
  obtain ⟨x,hx,y,hy,ne,eq⟩ := realized
  exact Erdos132.CongruenceDiameter.exists_rare_of_collision A tag
    (fun d => normLevel rho pi (score d)=k) detect
    ⟨x,hx,y,hy,ne,(detect x hx y hy ne).mp eq⟩

/-- All certified distinct levels give distinct rare lengths. -/
theorem count_certified_levels (A : Finset Plane) (grade : ℝ → ℕ) (T : Finset ℕ)
    (certified : ∀ k∈T, ∃ d∈rareDistances A, grade d=k) :
    T.card≤(rareDistances A).card := by
  classical
  have inc : T ⊆ (rareDistances A).image grade := by
    intro k hk
    obtain ⟨d,hd,eq⟩ := certified k hk
    exact mem_image.mpr ⟨d,hd,eq⟩
  exact (card_le_card inc).trans card_image_le

end Erdos132.BinaryValuationLevels
#print axioms Erdos132.BinaryValuationLevels.norm_leading
#print axioms Erdos132.BinaryValuationLevels.level_of_leading
#print axioms Erdos132.BinaryValuationLevels.first_level_iff
#print axioms Erdos132.BinaryValuationLevels.earlier_digit
#print axioms Erdos132.BinaryValuationLevels.level_ge_iff
#print axioms Erdos132.BinaryValuationLevels.rare_binary_grade
#print axioms Erdos132.BinaryValuationLevels.rare_at_binary_norm_level
#print axioms Erdos132.BinaryValuationLevels.rare_at_terminal_norm_level
#print axioms Erdos132.BinaryValuationLevels.count_certified_levels
