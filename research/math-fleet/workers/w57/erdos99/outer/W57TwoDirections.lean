import W57NarrowDirections
import W57Circumcircle

open Relation

namespace W57.TwoDirections

/-- The two unoriented unit directions represented by u and v. -/
def Signed (u v z : ℂ) : Prop := z=u ∨ z=-u ∨ z=v ∨ z=-v

private noncomputable def dot (a b : ℂ) : ℝ := a.re*b.re+a.im*b.im

private lemma dot_self {u : ℂ} (hu : ‖u‖=1) : dot u u=1 := by
  have h := Complex.normSq_eq_norm_sq u
  rw [hu,one_pow] at h
  exact h

private lemma determinant_or_acute {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ¬ Real.sqrt 3/2 ≤ |W57.Circumcircle.det u v|) :
    ∃ w : ℂ, (w=v ∨ w=-v) ∧ ‖w‖=1 ∧ 1/2 ≤ dot u w := by
  have hu' := dot_self hu
  have hv' := dot_self hv
  have hid : (W57.Circumcircle.det u v)^2+(dot u v)^2=1 := by
    calc
      _ = dot u u*dot v v := by unfold W57.Circumcircle.det dot; ring
      _ = 1 := by rw [hu',hv',one_mul]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hx := (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr (lt_of_not_ge h)
  rw [sq_abs] at hx
  have hbig : (1/2:ℝ)^2 < (dot u v)^2 := by nlinarith only [hid,hs,hx]
  by_cases hs' : 1/2 ≤ dot u v
  · exact ⟨v,Or.inl rfl,hv,hs'⟩
  · have hneg : dot u v < -(1/2) := by
      by_contra! hc
      nlinarith only [hbig,mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs'))
        (show 0 ≤ 1/2+dot u v by linarith only [hc])]
    refine ⟨-v,Or.inr rfl,(norm_neg _).trans hv,?_⟩
    have he : dot u (-v) = -dot u v := by simp only [dot,Complex.neg_re,Complex.neg_im]; ring
    rw [he]
    linarith only [hneg]

private theorem unique_of_acute {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → ℂ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j))
    (htri : ∀ i j k, dist (P i) (P j)=1 → dist (P j) (P k)=1 → dist (P i) (P k) ≠ 1)
    (hreach : ∀ i j, ReflTransGen (fun i j => dist (P i) (P j)=1) i j)
    {u w : ℂ} (hu : ‖u‖=1) (hw : ‖w‖=1) (hang : 1/2 ≤ dot u w)
    (hdir : ∀ i j, dist (P i) (P j)=1 → Signed u w (P j-P i)) :
    ∃ a b : ι, ∀ i j, dist (P a) (P b) ≤ dist (P i) (P j) →
      (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  let R (i j : ι) := P j-P i=u ∨ P j-P i=w
  have hunit {i j} (hr : R i j) : dist (P i) (P j)=1 := by
    rw [dist_comm,dist_eq_norm]
    rcases hr with h|h
    · rw [h,hu]
    · rw [h,hw]
  have hconn (i j : ι) : ReflTransGen (fun x y => R x y ∨ R y x) i j := by
    apply ReflTransGen.mono _ _ _ (hreach i j)
    intro x y hxy
    rcases hdir x y hxy with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (by rw [← neg_sub (P y) (P x),h,neg_neg]))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (by rw [← neg_sub (P y) (P x),h,neg_neg]))
  have hsym : dot w u=dot u w := by unfold dot; ring
  have huu := dot_self hu
  have hww := dot_self hw
  let ht (i : ι) := dot u (P i)
  have hinc {i j} (hij : R i j) : ht i < ht j := by
    have he : ht j-ht i=dot u (P j-P i) := by simp only [ht,dot,Complex.sub_re,Complex.sub_im]; ring
    rcases hij with h|h
    · rw [h,huu] at he; linarith only [he]
    · rw [h] at he; linarith only [he,hang]
  apply W57.NarrowDirections.unique_diameter P hsep htri R hunit hconn ht hinc
  intro i j k l hij hkl
  change (1/2:ℝ) ≤ dot (P j-P i) (P l-P k)
  rcases hij with h|h <;> rcases hkl with h'|h' <;> rw [h,h'] <;>
    first | exact hang | simpa only [hsym] using hang | rw [huu]; norm_num | rw [hww]; norm_num

private lemma integer_walk {ι : Type*} (P : ι → ℂ) {u v : ℂ}
    (hdir : ∀ i j, dist (P i) (P j)=1 → Signed u v (P j-P i))
    {i j : ι} (h : ReflTransGen (fun i j => dist (P i) (P j)=1) i j) :
    ∃ a b : ℤ, P j-P i=(a:ℂ)*u+(b:ℂ)*v := by
  induction h with
  | refl => exact ⟨0,0,by simp⟩
  | @tail x y _ hxy ih =>
    obtain ⟨a,b,hab⟩ := ih
    have hstep : ∃ c d : ℤ, P y-P x=(c:ℂ)*u+(d:ℂ)*v := by
      rcases hdir x y hxy with he | he | he | he
      · exact ⟨1,0,by simpa using he⟩
      · exact ⟨-1,0,by simpa using he⟩
      · exact ⟨0,1,by simpa using he⟩
      · exact ⟨0,-1,by simpa using he⟩
    obtain ⟨c,d,hcd⟩ := hstep
    refine ⟨a+c,b+d,?_⟩
    rw [show P y-P i=(P x-P i)+(P y-P x) by abel,hab,hcd]
    push_cast
    ring

/-- For a unit-connected triangle-free placement with two unit directions, either just
one unordered pair can maximize the distance, or every site difference is an integral
combination of the two directions with covolume at least √3/2. -/
theorem unique_or_lattice {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → ℂ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j))
    (htri : ∀ i j k, dist (P i) (P j)=1 → dist (P j) (P k)=1 → dist (P i) (P k) ≠ 1)
    (hreach : ∀ i j, ReflTransGen (fun i j => dist (P i) (P j)=1) i j)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hdir : ∀ i j, dist (P i) (P j)=1 → Signed u v (P j-P i)) :
    (∃ a b : ι, ∀ i j, dist (P a) (P b) ≤ dist (P i) (P j) →
      (i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∨
    (Real.sqrt 3/2 ≤ |W57.Circumcircle.det u v| ∧
      ∀ i j, ∃ a b : ℤ, P j-P i=(a:ℂ)*u+(b:ℂ)*v) := by
  by_cases hcov : Real.sqrt 3/2 ≤ |W57.Circumcircle.det u v|
  · exact Or.inr ⟨hcov,fun i j => integer_walk P hdir (hreach i j)⟩
  obtain ⟨w,hv',hw,hangle⟩ := determinant_or_acute hu hv hcov
  refine Or.inl (unique_of_acute P hsep htri hreach hu hw hangle ?_)
  intro i j h
  rcases hv' with rfl | rfl
  · exact hdir i j h
  · simpa only [Signed,neg_neg,or_left_comm,or_assoc,or_comm] using hdir i j h

#print axioms unique_or_lattice

end W57.TwoDirections
