import W57PocketExchange
import Mathlib.Analysis.Convex.StrictConvexSpace

open Set Metric EuclideanGeometry
open scoped Classical BigOperators

namespace W57.SparseSitesTwo

/-- Radial distances are small enough to remove one unit at each endpoint and still
retain at least half the separation whenever both radii are at least two. -/
private theorem radial_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    dist (a • u) (b • v) ≤ 2 * dist ((a-1) • u) ((b-1) • v) := by
  have chord (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (s • u) (t • v) ^ 2 = (s-t)^2 + s*t*‖u-v‖^2 := by
    simp only [dist_eq_norm,norm_sub_sq_real, norm_smul,Real.norm_of_nonneg hs,
      Real.norm_of_nonneg ht, real_inner_smul_left,real_inner_smul_right,hu,hv]
    ring
  have hprod : a*b ≤ 4*((a-1)*(b-1)) := by
    calc
      a*b ≤ (2*(a-1))*(2*(b-1)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = _ := by ring
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow,chord a b (by linarith) (by linarith),chord (a-1) (b-1) (by linarith) (by linarith)]
  nlinarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖u-v‖)]

/-- Moving toward the common anchor by exactly one unit is co-Lipschitz with
constant two on the complement of its open radius-two ball. -/
theorem common_anchor_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {o p r : E} (hp : 2 ≤ dist p o) (hr : 2 ≤ dist r o) :
    dist p r ≤ 2*dist ((1-(dist p o)⁻¹) • p + (dist p o)⁻¹ • o)
      ((1-(dist r o)⁻¹) • r + (dist r o)⁻¹ • o) := by
  let rad (x : E) := dist x o
  let dir (x : E) := (rad x)⁻¹ • (x-o)
  let T (x : E) := (1-(rad x)⁻¹) • x + (rad x)⁻¹ • o
  have rep {x : E} (hx : 2 ≤ rad x) :
      ‖dir x‖ = 1 ∧ rad x • dir x = x-o ∧ (rad x-1) • dir x = T x-o := by
    have hpos : 0 < rad x := by linarith
    have hone : rad x * (rad x)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have hmul : (rad x - 1) * (rad x)⁻¹ = 1 - (rad x)⁻¹ := by
      rw [sub_mul, hone,one_mul]
    constructor
    · rw [show dir x = (rad x)⁻¹ • (x-o) by rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        ← dist_eq_norm]
      exact inv_mul_cancel₀ hpos.ne'
    constructor
    · rw [show dir x = (rad x)⁻¹ • (x-o) by rfl,smul_smul,hone,one_smul]
    · dsimp only [dir,T]
      rw [smul_smul,hmul]
      module
  obtain ⟨hpu,hp0,hp1⟩ := rep hp
  obtain ⟨hru,hr0,hr1⟩ := rep hr
  have h := radial_half hpu hru hp hr
  rw [hp0,hr0,hp1,hr1,dist_sub_right,dist_sub_right] at h
  exact h


/-- Sites having no other point of the configuration at distance strictly below two. -/
noncomputable def sparse (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun x => ∀ y ∈ A, x ≠ y → 2 ≤ dist x y)

/-- The number of sparse sites is strictly less than the cardinality of every
vertex cover of the original diameter pairs. No triangle-freeness is assumed. -/
theorem card_lt_cover {A H : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H) :
    (sparse A).card < H.card := by
  classical
  let D := diam (A : Set ℝ²)
  let F := sparse A
  obtain ⟨o,ho,b,hb,hub⟩ := hA.2
  have hob : o ≠ b := by intro h; rw [h,dist_self] at hub; norm_num at hub
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (E99.ContactMinimal.one_le_diam hA)
  have original {p : ℝ²} (hp : p ∈ F) : p ∈ A := (Finset.mem_filter.mp hp).1
  have spaced {p : ℝ²} (hp : p ∈ F) {x : ℝ²} (hx : x ∈ A) (hne : p ≠ x) :
      2 ≤ dist p x := (Finset.mem_filter.mp hp).2 x hx hne
  have not_anchor {p : ℝ²} (hp : p ∈ F) : p ≠ o := by
    intro he
    subst p
    have h := spaced hp hb hob
    linarith only [hub,h]
  let a (p : ℝ²) : ℝ := (dist p o)⁻¹
  let insertAt (p : ℝ²) : ℝ² := (1-a p) • p + a p • o
  have coeff {p : ℝ²} (hp : p ∈ F) : 0 < a p ∧ a p < 1 ∧ a p * dist p o = 1 := by
    have h3 := spaced hp ho (not_anchor hp)
    have hd : 0 < dist p o := by linarith
    have hprod : a p * dist p o = 1 := inv_mul_cancel₀ hd.ne'
    refine ⟨inv_pos.mpr hd, ?_, hprod⟩
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn hd.le
    linarith only [hprod,hm,h3]
  have move_one {p : ℝ²} (hp : p ∈ F) : dist (insertAt p) p = 1 := by
    have hvec : insertAt p - p = a p • (o-p) := by dsimp only [insertAt]; module
    rw [dist_eq_norm,hvec,norm_smul, Real.norm_of_nonneg (coeff hp).1.le,
      ← dist_eq_norm,dist_comm o p]
    exact (coeff hp).2.2
  have move_inside {p c : ℝ²} (hp : p ∈ F) (hpc : dist p c ≤ D) (hoc : dist o c ≤ D) :
      dist (insertAt p) c < D := by
    exact combo_mem_ball_of_ne (mem_closedBall.mpr hpc) (mem_closedBall.mpr hoc)
      (not_anchor hp) (sub_pos.mpr (coeff hp).2.1) (coeff hp).1 (by ring)
  have inside_old {p x : ℝ²} (hp : p ∈ F) (hx : x ∈ A) : dist (insertAt p) x < D :=
    move_inside hp (dist_le_diam_of_mem A.finite_toSet.isBounded (original hp) hx)
      (dist_le_diam_of_mem A.finite_toSet.isBounded ho hx)
  have inside_new {p r : ℝ²} (hp : p ∈ F) (hr : r ∈ F) : dist (insertAt p) (insertAt r) < D := by
    apply move_inside hp
    · rw [dist_comm]
      exact (inside_old hr (original hp)).le
    · rw [dist_comm]
      exact (inside_old hr ho).le
  have sep_old {p x : ℝ²} (hp : p ∈ F) (hx : x ∈ A) : 1 ≤ dist (insertAt p) x := by
    rcases eq_or_ne p x with h | h
    · rw [← h,move_one hp]
    · have ht := dist_triangle x (insertAt p) p
      rw [dist_comm x p, dist_comm x (insertAt p), move_one hp] at ht
      linarith only [ht,spaced hp hx h]
  have sep_new {p r : ℝ²} (hp : p ∈ F) (hr : r ∈ F) (hne : p ≠ r) :
      1 ≤ dist (insertAt p) (insertAt r) := by
    have h := common_anchor_half (spaced hp ho (not_anchor hp)) (spaced hr ho (not_anchor hr))
    change dist p r ≤ 2 * dist (insertAt p) (insertAt r) at h
    linarith only [h,spaced hp (original hr) hne]
  have hinj : Set.InjOn insertAt (F : Set ℝ²) := by
    intro p hp r hr h
    by_contra hne
    have hs := sep_new hp hr hne
    rw [h,dist_self] at hs
    linarith
  let Q := F.image insertAt
  have hcardQ : Q.card = F.card := Finset.card_image_of_injOn hinj
  let X (_ : Fin 1) := Q
  let S := A \ H
  have hfixed (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hne : p ≠ q) :
      1 ≤ dist p q ∧ dist p q < D := by
    obtain ⟨hpA,hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hqA,hqH⟩ := Finset.mem_sdiff.mp hq
    exact ⟨hA.1 p hpA q hqA hne,lt_of_le_of_ne
      (dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA) (fun h =>
        (hcover p hpA q hqA h).elim hpH hqH)⟩
  have pockets : W57.PocketExchange.PocketBounds S X D := by
    constructor
    · intro _ z hz w hw hne
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨sep_new hp hr (fun h => hne (congrArg insertAt h)),inside_new hp hr⟩
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · intro x hx _ z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      rw [dist_comm x (insertAt p)]
      exact ⟨sep_old hp (Finset.mem_sdiff.mp hx).1, inside_old hp (Finset.mem_sdiff.mp hx).1⟩
  by_contra! h
  have hc : A.card ≤ S.card + ∑ i, (X i).card := by
    have hsum : (∑ i, (X i).card) = F.card := by simp [X,hcardQ]
    change A.card ≤ (A \ H).card + _
    rw [Finset.card_sdiff_of_subset hHA,hsum]
    have hle := Finset.card_le_card hHA
    change H.card ≤ F.card at h
    omega
  obtain ⟨B,hcard,hsep,hdiam⟩ := W57.PocketExchange.exists_exact_trial hD
    (Finset.card_pos.mpr ⟨o,ho⟩) hc hfixed pockets
  exact hdiam.ne (E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hmin hcard hsep hdiam.le).2

#print axioms card_lt_cover

end W57.SparseSitesTwo
