import SplitTerminalDVR

namespace Erdos132.SplitGradeGap
open Finset Erdos132.PlanarGram RamifiedLeadingNorm RamifiedGradeBlocks
open SplitTerminalMatching SplitTerminalDVR BinaryValuationLevels
open OMA.S_erdos_132 (rareDistances)

/-- The unequal-depth ultrametric identity follows from the prefix model. -/
theorem min_of_unequal_prefix {X P : Type*} (A : Finset X)
    (v : X → X → ℕ) (pref : ℕ → X → P)
    (model : ∀ x∈A, ∀ y∈A, x≠y → ∀ k,
      k≤v x y ↔ pref k x=pref k y)
    (x : X) (hx : x∈A) (y : X) (hy : y∈A) (z : X) (hz : z∈A)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ne : v x y≠v x z) : v y z=min (v x y) (v x z) := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le]
    have p := (model x hx y hy xy (v x y)).mp le_rfl
    have q := (model x hx z hz xz (v x y)).mp h.le
    have ge := (model y hy z hz yz (v x y)).mpr (p.symm.trans q)
    apply le_antisymm _ ge
    by_contra! bad
    have s := (model y hy z hz yz (v x y+1)).mp (by omega)
    have t := (model x hx z hz xz (v x y+1)).mp (by omega)
    have impossible := (model x hx y hy xy (v x y+1)).mpr (t.trans s.symm)
    omega
  · rw [min_eq_right h.le]
    have p := (model x hx y hy xy (v x z)).mp h.le
    have q := (model x hx z hz xz (v x z)).mp le_rfl
    have ge := (model y hy z hz yz (v x z)).mpr (p.symm.trans q)
    apply le_antisymm _ ge
    by_contra! bad
    have s := (model y hy z hz yz (v x z+1)).mp (by omega)
    have t := (model x hx y hy xy (v x z+1)).mp (by omega)
    have impossible := (model x hx z hz xz (v x z+1)).mpr (t.trans s)
    omega

/-- Matching holds one level below the terminal grade as well. -/
theorem near_terminal_unique {X : Type*} (A : Finset X)
    (l r : X → X → ℕ)
    (dl : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      l x y=l x z → l x y<l y z)
    (dr : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      r x y=r x z → r x y<r y z)
    (k K : ℕ) (near : K≤k+1)
    (upper : ∀ y∈A, ∀ z∈A, y≠z → l y z+r y z≤K)
    (x : X) (hx : x∈A) (y : X) (hy : y∈A) (z : X) (hz : z∈A)
    (xy : x≠y) (xz : x≠z)
    (ey : l x y+r x y=k) (ez : l x z+r x z=k)
    (same : l x y=l x z) : y=z := by
  by_contra yz
  have eq : r x y=r x z := by omega
  have hl := dl x hx y hy z hz xy xz yz same
  have hr := dr x hx y hy z hz xy xz yz eq
  have hu := upper y hy z hz yz
  omega

/-- A label with at most two injective local tags is rare. -/
theorem rare_of_local_tags {T : Type*} [DecidableEq T]
    (A : Finset Plane) (d : ℝ)
    (hd : d∈A.offDiag.image (fun p => dist p.1 p.2))
    (tags : Finset T) (tag : Plane → Plane → T) (small : tags.card≤2)
    (memtag : ∀ x∈A, ∀ y∈A, x≠y → dist x y=d → tag x y∈tags)
    (unique : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z →
      dist x y=d → dist x z=d → tag x y=tag x z → y=z) :
    d∈rareDistances A := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have bound (x : Plane) : (E.filter (fun p => p.1=x)).card≤tags.card := by
    apply card_le_card_of_injOn (fun p : Plane × Plane => tag p.1 p.2)
    · intro p hp
      obtain ⟨he,_⟩ := mem_filter.mp hp
      obtain ⟨hm,hp⟩ := mem_filter.mp he
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hm
      exact memtag p.1 ha p.2 hb ne hp
    · intro p hp q hq eq
      obtain ⟨he,hp₁⟩ := mem_filter.mp hp
      obtain ⟨hf,hq₁⟩ := mem_filter.mp hq
      obtain ⟨hm,hd₁⟩ := mem_filter.mp he
      obtain ⟨hn,hd₂⟩ := mem_filter.mp hf
      obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hm
      obtain ⟨_,hh,ne'⟩ := mem_offDiag.mp hn
      have first : p.1=q.1 := hp₁.trans hq₁.symm
      rw [←first] at ne' hd₂ eq
      exact Prod.ext first (unique p.1 ha p.2 hb q.2 hh ne ne' hd₁ hd₂ eq)
  have count : E.card≤2*A.card := calc
    E.card = ∑ x∈A, (E.filter (fun p => p.1=x)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)
    _ ≤ ∑ x∈A, tags.card := sum_le_sum (fun x _ => bound x)
    _ = A.card*tags.card := by simp
    _ ≤ A.card*2 := Nat.mul_le_mul_left _ small
    _ = 2*A.card := Nat.mul_comm _ _
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul count⟩

theorem near_terminal_rare (A : Finset Plane) (l r : Plane → Plane → ℕ)
    (dl : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      l x y=l x z → l x y<l y z)
    (dr : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      r x y=r x z → r x y<r y z)
    (k K : ℕ) (near : K≤k+1)
    (upper : ∀ y∈A, ∀ z∈A, y≠z → l y z+r y z≤K)
    (d : ℝ) (hd : d∈A.offDiag.image (fun p => dist p.1 p.2))
    (T : Finset ℕ) (small : T.card≤2)
    (model : ∀ x∈A, ∀ y∈A, x≠y → dist x y=d →
      l x y+r x y=k ∧ l x y∈T) : d∈rareDistances A := by
  apply rare_of_local_tags A d hd T l small
  · intro x hx y hy ne e
    exact (model x hx y hy ne e).2
  · intro x hx y hy z hz xy xz ey ez same
    exact near_terminal_unique A l r dl dr k K near upper x hx y hy z hz xy xz
      (model x hx y hy xy ey).1 (model x hx z hz xz ez).1 same

/-- Two integers in the same half of [0,k] are at most k/2 apart. -/
theorem half_gap {a b k : ℕ} (ha : a≤k) (hb : b≤k)
    (same : decide (2*a≤k)=decide (2*b≤k)) :
    2*(a-b)≤k ∧ 2*(b-a)≤k := by
  by_cases h₁ : 2*a≤k <;> by_cases h₂ : 2*b≤k
  · omega
  · simp [h₁,h₂] at same
  · simp [h₁,h₂] at same
  · omega

/-- Equal grades and distinct splits force a precise strictly lower
grade on the chord, with the drop equal to the split separation. -/
theorem half_chord {X : Type*} (A : Finset X)
    (l r : X → X → ℕ)
    (ml : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      l x y≠l x z → l y z=min (l x y) (l x z))
    (mr : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      r x y≠r x z → r y z=min (r x y) (r x z))
    (k : ℕ) (x : X) (hx : x∈A) (y : X) (hy : y∈A) (z : X) (hz : z∈A)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ey : l x y+r x y=k) (ez : l x z+r x z=k)
    (ne : l x y≠l x z)
    (same : decide (2*l x y≤k)=decide (2*l x z≤k)) :
    l y z+r y z<k ∧ k≤2*(l y z+r y z) := by
  have hl := ml x hx y hy z hz xy xz yz ne
  have hr := mr x hx y hy z hz xy xz yz (by omega)
  have gaps := half_gap (show l x y≤k by omega) (show l x z≤k by omega) same
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le] at hl
    rw [min_eq_right (show r x z≤r x y by omega)] at hr
    omega
  · rw [min_eq_right h.le] at hl
    rw [min_eq_left (show r x y≤r x z by omega)] at hr
    omega

/-- If the upper half of the grade spectrum has a gap below a
near-terminal grade, every physical label at that grade is rare. -/
theorem gap_rare (A : Finset Plane) (l r : Plane → Plane → ℕ)
    (dl : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      l x y=l x z → l x y<l y z)
    (dr : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      r x y=r x z → r x y<r y z)
    (ml : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      l x y≠l x z → l y z=min (l x y) (l x z))
    (mr : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      r x y≠r x z → r y z=min (r x y) (r x z))
    (k K : ℕ) (near : K≤k+1)
    (upper : ∀ y∈A, ∀ z∈A, y≠z → l y z+r y z≤K)
    (gap : ∀ y∈A, ∀ z∈A, y≠z → l y z+r y z<k →
      k≤2*(l y z+r y z) → False)
    (d : ℝ) (hd : d∈A.offDiag.image (fun p => dist p.1 p.2))
    (model : ∀ x∈A, ∀ y∈A, x≠y → dist x y=d → l x y+r x y=k) :
    d∈rareDistances A := by
  apply rare_of_local_tags A d hd (Finset.univ : Finset Bool)
    (fun x y => decide (2*l x y≤k)) (by simp)
  · intro x hx y hy ne e
    exact mem_univ _
  · intro x hx y hy z hz xy xz ey ez same
    have e₁ := model x hx y hy xy ey
    have e₂ := model x hx z hz xz ez
    by_cases h : l x y=l x z
    · exact near_terminal_unique A l r dl dr k K near upper x hx y hy z hz xy xz e₁ e₂ h
    · by_contra yz
      obtain ⟨lt,ge⟩ := half_chord A l r ml mr k x hx y hy z hz xy xz yz e₁ e₂ h same
      exact gap y hy z hz yz lt ge

theorem two_rare_distinct_grade (A : Finset Plane) (grade : ℝ → ℕ)
    (d : ℝ) (hd : d∈rareDistances A) (pos : 0<grade d)
    (unit : ∃ e∈rareDistances A, grade e=0) : 2≤(rareDistances A).card := by
  classical
  obtain ⟨e,he,eg⟩ := unit
  have ne : d≠e := by
    intro eq
    rw [eq,eg] at pos
    omega
  have h := Finset.one_lt_card.mpr ⟨d,hd,e,he,ne⟩
  omega

/-- The entire normalized split binary model is ruled out when the
maximum sum is 1 or 2. No hypothesis on individual split counts. -/
theorem two_rare_small_max (A : Finset Plane) (l r : Plane → Plane → ℕ)
    (dl : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      l x y=l x z → l x y<l y z)
    (dr : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      r x y=r x z → r x y<r y z)
    (ml : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      l x y≠l x z → l y z=min (l x y) (l x z))
    (mr : ∀ x∈A, ∀ y∈A, ∀ z∈A, x≠y → x≠z → y≠z →
      r x y≠r x z → r y z=min (r x y) (r x z))
    (grade : ℝ → ℕ) (K : ℕ) (positive : 0<K) (small : K≤2)
    (upper : ∀ y∈A, ∀ z∈A, y≠z → l y z+r y z≤K)
    (model : ∀ x∈A, ∀ y∈A, x≠y → grade (dist x y)=l x y+r x y)
    (d : ℝ) (hd : d∈A.offDiag.image (fun p => dist p.1 p.2))
    (dg : grade d=K) (unit : ∃ e∈rareDistances A, grade e=0) :
    2≤(rareDistances A).card := by
  classical
  by_cases has : ∃ e∈A.offDiag.image (fun p => dist p.1 p.2), grade e=1
  · obtain ⟨e,he,eg⟩ := has
    have rare := near_terminal_rare A l r dl dr 1 K (by omega) upper e he (Finset.range 2)
      (by simp) (by
        intro x hx y hy ne eq
        have h := model x hx y hy ne
        rw [eq,eg] at h
        refine ⟨h.symm,Finset.mem_range.mpr ?_⟩
        omega)
    exact two_rare_distinct_grade A grade e rare (by omega) unit
  · have gap : ∀ y∈A, ∀ z∈A, y≠z → l y z+r y z<K →
        K≤2*(l y z+r y z) → False := by
      intro y hy z hz ne lt ge
      have g := model y hy z hz ne
      exact has ⟨dist y z,mem_image.mpr ⟨(y,z),mem_offDiag.mpr ⟨hy,hz,ne⟩,rfl⟩,
        by omega⟩
    have rare := gap_rare A l r dl dr ml mr K K (by omega) upper gap d hd (by
      intro x hx y hy ne eq
      have h := model x hx y hy ne
      rw [eq,dg] at h
      exact h.symm)
    exact two_rare_distinct_grade A grade d rare (by omega) unit

variable {R : Type*} [CommRing R] [IsDomain R]

theorem depth_min_on_sites (rho : R →+* ZMod 2) (pi : R)
    (pn : pi≠0) (pz : rho pi=0) (complete : LeadingComplete rho pi)
    (A : Finset Plane) (z : Plane → R) (inj : Set.InjOn z (A:Set Plane))
    (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (w : Plane) (hw : w∈A)
    (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (ne : depth rho pi (z x-z y)≠depth rho pi (z x-z w)) :
    depth rho pi (z y-z w)=min (depth rho pi (z x-z y)) (depth rho pi (z x-z w)) := by
  apply min_of_unequal_prefix A (fun s t => depth rho pi (z s-z t))
    (fun k s => Prefix pi k (z s)) _ x hx y hy w hw xy xw yw ne
  intro s hs t ht st k
  have sep : z s≠z t := fun eq => st (inj hs ht eq)
  simpa [depth] using (level_ge_iff rho pi 1 (RingHom.id R) (by simp) pn pz
    (by simp) (by intro a ha; simpa using ha) complete (z s) (z t) sep k)

/-- Physical local-DVR endpoint. The chart normalization and the
global number-field realization are explicit hypotheses. -/
theorem two_rare_dvr_small [IsDiscreteValuationRing R]
    (rho : R →+* ZMod 2) (pi : R) (hp : Irreducible pi)
    (detect : ∀ x : R, rho x≠0 ↔ IsUnit x)
    (A : Finset Plane) (z w : Plane → R)
    (iz : Set.InjOn z (A:Set Plane)) (iw : Set.InjOn w (A:Set Plane))
    (score : ℝ → R)
    (scores : ∀ x∈A, ∀ y∈A, score (dist x y)=(z x-z y)*(w x-w y))
    (ha : ∃ x∈A, ∃ y∈A, rho (z x)≠rho (z y))
    (hb : ∃ x∈A, ∃ y∈A, rho (w x)≠rho (w y))
    (K : ℕ) (positive : 0<K) (small : K≤2)
    (upper : ∀ x∈A, ∀ y∈A, x≠y → depth rho pi (score (dist x y))≤K)
    (d : ℝ) (hd : d∈A.offDiag.image (fun p => dist p.1 p.2))
    (dg : depth rho pi (score d)=K) : 2≤(rareDistances A).card := by
  have pz : rho pi=0 := by
    by_contra e
    exact hp.not_isUnit ((detect pi).mp e)
  have comp := complete_of_dvr rho pi hp detect
  let l (x y : Plane) := depth rho pi (z x-z y)
  let r (x y : Plane) := depth rho pi (w x-w y)
  have product (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      depth rho pi (score (dist x y))=l x y+r x y :=
    product_grade rho pi hp.ne_zero pz comp A z w iz iw score scores x hx y hy ne
  apply two_rare_small_max A l r
    (deeper_on_sites rho pi hp.ne_zero pz comp A z iz)
    (deeper_on_sites rho pi hp.ne_zero pz comp A w iw)
    (depth_min_on_sites rho pi hp.ne_zero pz comp A z iz)
    (depth_min_on_sites rho pi hp.ne_zero pz comp A w iw)
    (fun e => depth rho pi (score e)) K positive small _ product d hd dg
  · intro x hx y hy ne
    rw [←product x hx y hy ne]
    exact upper x hx y hy ne
  · exact unit_grade_rare rho pi hp.ne_zero pz comp A z w iz iw score scores ha hb

end Erdos132.SplitGradeGap

#print axioms Erdos132.SplitGradeGap.min_of_unequal_prefix
#print axioms Erdos132.SplitGradeGap.near_terminal_unique
#print axioms Erdos132.SplitGradeGap.rare_of_local_tags
#print axioms Erdos132.SplitGradeGap.near_terminal_rare
#print axioms Erdos132.SplitGradeGap.half_gap
#print axioms Erdos132.SplitGradeGap.half_chord
#print axioms Erdos132.SplitGradeGap.gap_rare
#print axioms Erdos132.SplitGradeGap.two_rare_distinct_grade
#print axioms Erdos132.SplitGradeGap.two_rare_small_max
#print axioms Erdos132.SplitGradeGap.depth_min_on_sites
#print axioms Erdos132.SplitGradeGap.two_rare_dvr_small
