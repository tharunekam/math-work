import FleetHelpers.RankCover

namespace FleetHelpers.RankCoverFinite

open scoped BigOperators

noncomputable def mass {ι : Type*} [Fintype ι] (p : ι → ℝ) (S : ι → Prop) : ℝ := by
  classical
  exact ∑ i, if S i then p i else 0

def path {ι κ : Type*} (edge : ι → κ → Prop) (j b : κ) (a : ι) : Prop :=
  ¬edge a j ∧ edge a b

theorem mass_mono {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    {S T : ι → Prop} (h : ∀ i, S i → T i) : mass p S ≤ mass p T := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : S i
  · simp [hs,h i hs]
  · by_cases ht : T i <;> simp [hs,ht,hp i]

theorem mass_complement {ι : Type*} [Fintype ι] (p : ι → ℝ) (S : ι → Prop) :
    mass p (fun i => ¬S i) = (∑ i, p i) - mass p S := by
  classical
  unfold mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : S i <;> simp [h]

theorem path_difference {ι κ : Type*} [Fintype ι] (p : ι → ℝ) (edge : ι → κ → Prop)
    (j b : κ) :
    mass p (path edge j b) - mass p (path edge b j) =
      mass p (fun a => ¬edge a j) - mass p (fun a => ¬edge a b) := by
  classical
  simp only [mass,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : edge i j <;> by_cases g : edge i b <;> simp [path,h,g]

theorem full_class {ι : Type*} (S T marked : ι → Prop)
    (h : ∀ a c, S a → T c → marked a ∨ marked c) :
    (∀ a, S a → marked a) ∨ (∀ c, T c → marked c) := by
  classical
  by_cases hs : ∀ a, S a → marked a
  · exact Or.inl hs
  · right
    push_neg at hs
    obtain ⟨a,ha,hmiss⟩ := hs
    intro c hc
    exact (h a c ha hc).resolve_left hmiss

theorem maximal_pair_charge {ι κ : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (edge : ι → κ → Prop) (j b : κ) (marked : ι → Prop)
    (hmax : mass p (fun a => ¬edge a j) ≤ mass p (fun a => ¬edge a b))
    (hcover : ∀ a c, path edge j b a → path edge b j c → marked a ∨ marked c) :
    mass p (path edge j b) ≤ mass p marked := by
  have hd := path_difference p edge j b
  have hs : mass p (path edge j b) ≤ mass p (path edge b j) := by linarith only [hd,hmax]
  rcases full_class (path edge j b) (path edge b j) marked hcover with h | h
  · exact mass_mono p hp h
  · exact hs.trans (mass_mono p hp h)

noncomputable def incomingSum {ι κ : Type*} [Fintype ι] (p f : ι → ℝ)
    (edge : ι → κ → Prop) (b : κ) : ℝ := mass (fun a => p a*f a) (fun a => edge a b)

theorem sum_paths {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ) (w : κ → ℝ)
    (edge : ι → κ → Prop) (b : κ) :
    (∑ j, w j * mass p (path edge j b)) =
      incomingSum p (fun a => mass w (fun j => ¬edge a j)) edge b := by
  classical
  calc
    _ = ∑ j, ∑ a, if path edge j b a then w j*p a else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [mass, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      by_cases h : path edge j b a <;> simp [h]
    _ = ∑ a, ∑ j, if path edge j b a then w j*p a else 0 := Finset.sum_comm
    _ = _ := by
      unfold incomingSum mass
      refine Finset.sum_congr rfl ?_
      intro a _
      by_cases ha : edge a b
      · simp only [path,ha,and_true,if_true, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hj : edge a j <;> simp [hj,mul_comm]
      · simp [path,ha]

theorem summed_incoming_floor {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ)
    (w : κ → ℝ) (edge : ι → κ → Prop) (b : κ) (hp : ∀ a, 0 ≤ p a)
    (hw : ∀ j, 0 ≤ w j) (hB : 1 ≤ ∑ j, w j) :
    (∑ j, w j) * incomingSum p (fun a => max (1-mass w (edge a)) 0) edge b ≤
      incomingSum p (fun a => mass w (fun j => ¬edge a j)) edge b := by
  classical
  unfold incomingSum
  change (∑ j, w j) * (∑ a, if edge a b then _ else 0) ≤ ∑ a, if edge a b then _ else 0
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : edge a b
  · simp only [ha,if_true]
    have hU : 0 ≤ mass w (edge a) := by
      unfold mass
      exact Finset.sum_nonneg (fun j _ => by by_cases hj : edge a j <;> simp [hj,hw j])
    have hc : 0 ≤ mass w (fun j => ¬edge a j) := by
      unfold mass
      exact Finset.sum_nonneg (fun j _ => by by_cases hj : edge a j <;> simp [hj,hw j])
    rw [mass_complement] at hc ⊢
    have h := RankCover.incoming_floor (∑ j, w j) (mass w (edge a)) hB hU (sub_nonneg.mp hc)
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left h (hp a)
  · simp [ha]

theorem no_one_type_cover {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (w : κ → ℝ) (edge : ι → κ → Prop) (b : κ) (marked : κ → ι → Prop)
    (marginal residual : ℝ) (hp : ∀ a, 0 ≤ p a) (hw : ∀ j, 0 ≤ w j)
    (hB : 1 ≤ ∑ j, w j)
    (hmax : ∀ j, mass p (fun a => ¬edge a j) ≤ mass p (fun a => ¬edge a b))
    (hcover : ∀ j a c, path edge j b a → path edge b j c → marked j a ∨ marked j c)
    (hrecord : (∑ j, w j*mass p (marked j)) ≤ marginal)
    (hi : 0 < incomingSum p (fun a => max (1-mass w (edge a)) 0) edge b)
    (stationary : 8*marginal =
      6*incomingSum p (fun a => max (1-mass w (edge a)) 0) edge b - 3*residual^2) : False := by
  have hsum : (∑ j, w j*mass p (path edge j b)) ≤ marginal := by
    apply le_trans _ hrecord
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (maximal_pair_charge p hp edge j b (marked j) (hmax j) (hcover j)) (hw j))
  rw [sum_paths] at hsum
  exact RankCover.maximum_exclusion _ _ _ _ hB hi
    ((summed_incoming_floor p w edge b hp hw hB).trans hsum) stationary

end FleetHelpers.RankCoverFinite
