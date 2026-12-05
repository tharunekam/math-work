import CollinearRare
import PlanarGram
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ObtuseRays
open Finset
open scoped Classical
open Erdos132.CollinearRare (Plane realized_pos)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Abstract squared-distance chart for two rays meeting at a nonacute angle.
The common apex, if present, is assigned to just one ray. -/
structure Model (A : Finset Plane) where
  radius : Plane → ℝ
  side : Plane → Bool
  cosine : ℝ
  nonneg : ∀ x ∈ A, 0 ≤ radius x
  obtuse : cosine ≤ 0
  side_inj : ∀ {x y}, x ∈ A → y ∈ A → side x = side y → radius x = radius y → x = y
  zero_inj : ∀ {x y}, x ∈ A → y ∈ A → radius x = 0 → radius y = 0 → x = y
  same_sq : ∀ {x y}, x ∈ A → y ∈ A → side x = side y →
    dist x y ^ 2 = (radius x - radius y)^2
  cross_sq : ∀ {x y}, x ∈ A → y ∈ A → side x ≠ side y →
    dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2*cosine*radius x*radius y

private theorem zero_of_sq {a : ℝ} (h : a^2 = 0) : a = 0 := by
  rw [pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

/-- A point distinguishes by distance all sites whose radii are no greater
than its own. The conclusion includes the equality and apex boundary cases. -/
theorem pinned_injective {A : Finset Plane} (M : Model A)
    {p y z : Plane} (hp : p ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (ly : M.radius y ≤ M.radius p) (lz : M.radius z ≤ M.radius p)
    (equal : dist p y = dist p z) : y = z := by
  have eq2 := congrArg (fun t : ℝ => t^2) equal
  have p0 := M.nonneg p hp
  have y0 := M.nonneg y hy
  have z0 := M.nonneg z hz
  have cp := mul_nonpos_of_nonpos_of_nonneg M.obtuse p0
  by_cases sy : M.side p = M.side y
  · by_cases sz : M.side p = M.side z
    · have sq : (M.radius p - M.radius y)^2 = (M.radius p - M.radius z)^2 := by
        rw [← M.same_sq hp hy sy, ← M.same_sq hp hz sz, eq2]
      have er : M.radius y = M.radius z := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h <;> linarith
      exact M.side_inj hy hz (sy.symm.trans sz) er
    · have ey := M.same_sq hp hy sy
      have ez := M.cross_sq hp hz sz
      have cross := mul_nonpos_of_nonpos_of_nonneg cp z0
      have prod := mul_nonneg y0 (sub_nonneg.mpr ly)
      have yy : M.radius y ^ 2 = 0 := by
        nlinarith only [ey,ez,eq2,cross,prod,sq_nonneg (M.radius y),sq_nonneg (M.radius z)]
      have zz : M.radius z ^ 2 = 0 := by
        nlinarith only [ey,ez,eq2,cross,prod,sq_nonneg (M.radius y),sq_nonneg (M.radius z)]
      exact M.zero_inj hy hz (zero_of_sq yy) (zero_of_sq zz)
  · by_cases sz : M.side p = M.side z
    · have ey := M.cross_sq hp hy sy
      have ez := M.same_sq hp hz sz
      have cross := mul_nonpos_of_nonpos_of_nonneg cp y0
      have prod := mul_nonneg z0 (sub_nonneg.mpr lz)
      have yy : M.radius y ^ 2 = 0 := by
        nlinarith only [ey,ez,eq2,cross,prod,sq_nonneg (M.radius y),sq_nonneg (M.radius z)]
      have zz : M.radius z ^ 2 = 0 := by
        nlinarith only [ey,ez,eq2,cross,prod,sq_nonneg (M.radius y),sq_nonneg (M.radius z)]
      exact M.zero_inj hy hz (zero_of_sq yy) (zero_of_sq zz)
    · have ey := M.cross_sq hp hy sy
      have ez := M.cross_sq hp hz sz
      have fact : (M.radius y - M.radius z) *
          (M.radius y + M.radius z - 2*M.cosine*M.radius p) = 0 := by
        linear_combination eq2 - ey + ez
      have radii : M.radius y = M.radius z := by
        rcases mul_eq_zero.mp fact with h | h <;> linarith
      have sides : M.side y = M.side z := by
        cases a : M.side p <;> cases b : M.side y <;> cases c : M.side z <;>
          simp_all
      exact M.side_inj hy hz sides radii

private def before {A : Finset Plane} (M : Model A) (x y : Plane) : Prop :=
  M.radius x < M.radius y ∨
    (M.radius x = M.radius y ∧ M.side x = false ∧ M.side y = true)

private theorem before_le {A : Finset Plane} (M : Model A) {x y : Plane}
    (h : before M x y) : M.radius x ≤ M.radius y := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

private theorem reverse_le {A : Finset Plane} (M : Model A) {x y : Plane}
    (h : ¬ before M x y) : M.radius y ≤ M.radius x := by
  exact le_of_not_gt (fun lt => h (Or.inl lt))

/-- Every ordered edge can be coded injectively by the larger-radius endpoint
and a bit specifying whether that endpoint was first. Ties are oriented by ray. -/
theorem ordered_edges_le_twice {A : Finset Plane} (M : Model A) (d : ℝ) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2*A.card := by
  classical
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  let T := A ×ˢ (Finset.univ : Finset Bool)
  let code (p : Plane × Plane) : Plane × Bool :=
    if before M p.1 p.2 then (p.2,true) else (p.1,false)
  have data {a b : Plane} (h : (a,b) ∈ F) :
      a ∈ A ∧ b ∈ A ∧ dist a b = d := by
    obtain ⟨hab,hd⟩ := mem_filter.mp h
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
    exact ⟨ha,hb,hd⟩
  have bound : F.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb,_⟩ := data hab
      by_cases h : before M a b
      · simp [T,code,h,hb]
      · simp [T,code,h,ha]
    · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
      obtain ⟨ha,hb,hd⟩ := data hab
      obtain ⟨hu,hv,hd'⟩ := data huv
      by_cases h : before M a b <;> by_cases h' : before M u v <;>
        simp [code,h,h'] at he
      · subst v
        have eq : dist b a = dist b u := by
          rw [dist_comm b a,dist_comm b u,hd,hd']
        exact Prod.ext (pinned_injective M hb ha hu (before_le M h) (before_le M h') eq) rfl
      · subst u
        exact Prod.ext rfl
          (pinned_injective M ha hb hv (reverse_le M h) (reverse_le M h') (hd.trans hd'.symm))
  have size : T.card = A.card*2 := by simp [T]
  change F.card ≤ _
  omega

theorem all_rare {A : Finset Plane} (M : Model A) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,realized_pos hd,Nat.div_le_of_le_mul (ordered_edges_le_twice M d)⟩

/-- In fact at least n−1 different distances are rare, as on a line. -/
theorem pred_card_le_rare {A : Finset Plane} (M : Model A) :
    A.card - 1 ≤ (rareDistances A).card := by
  classical
  obtain empty | active := A.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨p,hp,maximal⟩ := A.exists_max_image M.radius active
  rw [all_rare M,← card_erase_of_mem hp]
  apply Finset.card_le_card_of_injOn (fun y => dist p y)
  · intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    exact mem_image.mpr ⟨(p,y),mem_offDiag.mpr ⟨hp,mem,ne.symm⟩,rfl⟩
  · intro y hy z hz eq
    have ya := (mem_erase.mp hy).2
    have za := (mem_erase.mp hz).2
    exact pinned_injective M hp ya za (maximal y ya) (maximal z za) eq

/-- Concrete normalized coordinate chart; translation by an arbitrary common
apex is allowed. The first ray is horizontal, the second has direction (c,s). -/
def model_of_coordinates (A : Finset Plane) (o : Plane)
    (r : Plane → ℝ) (b : Plane → Bool) (c s : ℝ)
    (unit : c^2+s^2=1) (obtuse : c ≤ 0)
    (nonneg : ∀ x ∈ A, 0 ≤ r x)
    (coords : ∀ x ∈ A,
      x 0 = o 0 + (if b x then c*r x else r x) ∧
      x 1 = o 1 + (if b x then s*r x else 0)) : Model A := by
  refine ⟨r,b,c,nonneg,obtuse,?_,?_,?_,?_⟩
  · intro x y hx hy side rad
    obtain ⟨x0,x1⟩ := coords x hx
    obtain ⟨y0,y1⟩ := coords y hy
    rw [side,rad] at x0 x1
    ext i
    fin_cases i
    · exact x0.trans y0.symm
    · exact x1.trans y1.symm
  · intro x y hx hy rx ry
    obtain ⟨x0,x1⟩ := coords x hx
    obtain ⟨y0,y1⟩ := coords y hy
    simp [rx] at x0 x1
    simp [ry] at y0 y1
    ext i
    fin_cases i
    · exact x0.trans y0.symm
    · exact x1.trans y1.symm
  · intro x y hx hy side
    obtain ⟨x0,x1⟩ := coords x hx
    obtain ⟨y0,y1⟩ := coords y hy
    have eq := Erdos132.PlanarGram.sqDist_coords x y
    rw [Erdos132.PlanarGram.sqDist,x0,x1,y0,y1,side] at eq
    cases h : b y
    · simp [h] at eq
      linear_combination eq
    · simp [h] at eq
      linear_combination eq + (r x-r y)^2 * unit
  · intro x y hx hy side
    obtain ⟨x0,x1⟩ := coords x hx
    obtain ⟨y0,y1⟩ := coords y hy
    have eq := Erdos132.PlanarGram.sqDist_coords x y
    rw [Erdos132.PlanarGram.sqDist,x0,x1,y0,y1] at eq
    cases h : b x <;> cases k : b y <;> simp [h,k] at side eq
    · linear_combination eq + (r y)^2 * unit
    · linear_combination eq + (r x)^2 * unit

end Erdos132.ObtuseRays

#print axioms Erdos132.ObtuseRays.pinned_injective
#print axioms Erdos132.ObtuseRays.ordered_edges_le_twice
#print axioms Erdos132.ObtuseRays.all_rare
#print axioms Erdos132.ObtuseRays.pred_card_le_rare
#print axioms Erdos132.ObtuseRays.model_of_coordinates
