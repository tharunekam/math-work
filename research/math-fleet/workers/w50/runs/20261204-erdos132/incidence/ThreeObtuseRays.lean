import CollinearRare
import PlanarGram
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ThreeObtuseRays
open Finset
open scoped Classical
open Erdos132.CollinearRare (Plane realized_pos)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Three rays from an apex, with nonpositive pairwise direction dot products.
The zero-radius site belongs to exactly one side. -/
structure Model (A : Finset Plane) where
  radius : Plane → ℝ
  side : Plane → Fin 3
  cosine : Fin 3 → Fin 3 → ℝ
  nonneg : ∀ x ∈ A, 0 ≤ radius x
  obtuse : ∀ i j, i ≠ j → cosine i j ≤ 0
  side_inj : ∀ {x y}, x ∈ A → y ∈ A → side x = side y → radius x = radius y → x = y
  zero_inj : ∀ {x y}, x ∈ A → y ∈ A → radius x = 0 → radius y = 0 → x = y
  same_sq : ∀ {x y}, x ∈ A → y ∈ A → side x = side y →
    dist x y ^ 2 = (radius x - radius y)^2
  cross_sq : ∀ {x y}, x ∈ A → y ∈ A → side x ≠ side y →
    dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 -
      2 * cosine (side x) (side y) * radius x * radius y

private def bit (i j : Fin 3) : Bool :=
  if i = 0 then decide (j = 1) else decide (j = 0)

private theorem bit_inj {i j k : Fin 3} (hj : i ≠ j) (hk : i ≠ k)
    (h : bit i j = bit i k) : j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [bit]

private theorem same_pin {A : Finset Plane} (M : Model A)
    {p y z : Plane} (hp : p ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (sy : M.side p = M.side y) (sz : M.side p = M.side z)
    (ly : M.radius y ≤ M.radius p) (lz : M.radius z ≤ M.radius p)
    (eq : dist p y = dist p z) : y = z := by
  have h : (M.radius p - M.radius y)^2 = (M.radius p - M.radius z)^2 := by
    rw [← M.same_sq hp hy sy, ← M.same_sq hp hz sz, eq]
  apply M.side_inj hy hz (sy.symm.trans sz)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> linarith

private theorem cross_pin {A : Finset Plane} (M : Model A)
    {p y z : Plane} (hp : p ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (sy : M.side p ≠ M.side y) (sz : M.side p ≠ M.side z)
    (s : M.side y = M.side z) (eq : dist p y = dist p z) : y = z := by
  have ey := M.cross_sq hp hy sy
  have ez := M.cross_sq hp hz sz
  rw [← s] at ez
  have eq2 := congrArg (fun t : ℝ => t^2) eq
  have fact : (M.radius y - M.radius z) *
      (M.radius y + M.radius z - 2 * M.cosine (M.side p) (M.side y) * M.radius p) = 0 := by
    linear_combination eq2 - ey + ez
  have cp := mul_nonpos_of_nonpos_of_nonneg (M.obtuse _ _ sy) (M.nonneg p hp)
  have y0 := M.nonneg y hy
  have z0 := M.nonneg z hz
  apply M.side_inj hy hz s
  rcases mul_eq_zero.mp fact with h | h <;> linarith

/-- A same-ray predecessor and a cross-ray neighbor cannot have the
same distance from the larger-radius endpoint. -/
theorem same_cross_disjoint {A : Finset Plane} (M : Model A)
    {p y z : Plane} (hp : p ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (sy : M.side p = M.side y) (sz : M.side p ≠ M.side z)
    (ly : M.radius y ≤ M.radius p) (eq : dist p y = dist p z) : False := by
  have ey := M.same_sq hp hy sy
  have ez := M.cross_sq hp hz sz
  have eq2 := congrArg (fun t : ℝ => t^2) eq
  have cp := mul_nonpos_of_nonpos_of_nonneg (M.obtuse _ _ sz) (M.nonneg p hp)
  have cross := mul_nonpos_of_nonpos_of_nonneg cp (M.nonneg z hz)
  have prod := mul_nonneg (M.nonneg y hy) (sub_nonneg.mpr ly)
  have yy : M.radius y ^ 2 = 0 := by
    nlinarith only [ey,ez,eq2,cross,prod,sq_nonneg (M.radius y),sq_nonneg (M.radius z)]
  have zz : M.radius z ^ 2 = 0 := by
    nlinarith only [ey,ez,eq2,cross,prod,sq_nonneg (M.radius y),sq_nonneg (M.radius z)]
  have y0 : M.radius y = 0 := by
    rw [pow_two] at yy
    exact (mul_eq_zero.mp yy).elim id id
  have z0 : M.radius z = 0 := by
    rw [pow_two] at zz
    exact (mul_eq_zero.mp zz).elim id id
  exact sz (sy.trans (congrArg M.side (M.zero_inj hy hz y0 z0)))

private noncomputable def encode {A : Finset Plane} (M : Model A) (p : Plane × Plane) :
    Plane × Bool :=
  if M.side p.1 = M.side p.2 then
    if M.radius p.1 < M.radius p.2 then (p.2,true) else (p.1,false)
  else (p.1,bit (M.side p.1) (M.side p.2))

/-- Charge an internal edge twice to its larger endpoint; charge a cross
edge once to each endpoint. The two cross slots at a site are disjoint
from its internal-predecessor slots. -/
theorem ordered_edges_le_twice {A : Finset Plane} (M : Model A) (d : ℝ) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2*A.card := by
  classical
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  let T := A ×ˢ (Finset.univ : Finset Bool)
  have data {a b : Plane} (h : (a,b) ∈ F) :
      a ∈ A ∧ b ∈ A ∧ dist a b = d := by
    obtain ⟨hab,hd⟩ := mem_filter.mp h
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
    exact ⟨ha,hb,hd⟩
  have bound : F.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (encode M)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb,_⟩ := data hab
      by_cases s : M.side a = M.side b
      · by_cases l : M.radius a < M.radius b <;> simp [T,encode,s,l,ha,hb]
      · simp [T,encode,s,ha]
    · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
      obtain ⟨ha,hb,hd⟩ := data hab
      obtain ⟨hu,hv,hd'⟩ := data huv
      by_cases s : M.side a = M.side b
      · by_cases t : M.side u = M.side v
        · by_cases l : M.radius a < M.radius b <;>
            by_cases m : M.radius u < M.radius v <;>
            simp [encode,s,t,l,m] at he
          · subst v
            have eq : dist b a = dist b u := by rw [dist_comm b a,dist_comm b u,hd,hd']
            exact Prod.ext (same_pin M hb ha hu s.symm t.symm l.le m.le eq) rfl
          · subst u
            exact Prod.ext rfl (same_pin M ha hb hv s t (le_of_not_gt l)
              (le_of_not_gt m) (hd.trans hd'.symm))
        · by_cases l : M.radius a < M.radius b
          · have ep : b = u := by
              simpa [encode,s,t,l] using congrArg Prod.fst he
            subst u
            have eq : dist b a = dist b v := by rw [dist_comm b a,hd,hd']
            exact (same_cross_disjoint M hb ha hv s.symm t l.le eq).elim
          · have ep : a = u := by
              simpa [encode,s,t,l] using congrArg Prod.fst he
            subst u
            exact (same_cross_disjoint M ha hb hv s t (le_of_not_gt l) (hd.trans hd'.symm)).elim
      · by_cases t : M.side u = M.side v
        · by_cases m : M.radius u < M.radius v
          · have ep : a = v := by
              simpa [encode,s,t,m] using congrArg Prod.fst he
            subst v
            have eq : dist a u = dist a b := by rw [dist_comm a u,hd',hd]
            exact (same_cross_disjoint M ha hu hb t.symm s m.le eq).elim
          · have ep : a = u := by
              simpa [encode,s,t,m] using congrArg Prod.fst he
            subst u
            exact (same_cross_disjoint M ha hv hb t s (le_of_not_gt m) (hd'.trans hd.symm)).elim
        · have ep : a = u := by
            simpa [encode,s,t] using congrArg Prod.fst he
          subst u
          have eb : bit (M.side a) (M.side b) = bit (M.side a) (M.side v) := by
            simpa [encode,s,t] using congrArg Prod.snd he
          exact Prod.ext rfl (cross_pin M ha hb hv s t (bit_inj s t eb) (hd.trans hd'.symm))
  have size : T.card = A.card*2 := by simp [T]
  change F.card ≤ _
  omega

theorem all_rare {A : Finset Plane} (M : Model A) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,realized_pos hd,Nat.div_le_of_le_mul (ordered_edges_le_twice M d)⟩

/-- A largest-radius pin distinguishes the same ray from both other rays;
at most two sites can share a distance from it. -/
theorem pred_card_le_twice_rare {A : Finset Plane} (M : Model A) :
    A.card - 1 ≤ 2 * (rareDistances A).card := by
  classical
  obtain empty | active := A.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨p,hp,maximal⟩ := A.exists_max_image M.radius active
  let T := rareDistances A ×ˢ (Finset.univ : Finset Bool)
  let f (y : Plane) := (dist p y,bit (M.side p) (M.side y))
  have b : (A.erase p).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      have h : dist p y ∈ rareDistances A := by
        rw [all_rare M]
        exact mem_image.mpr ⟨(p,y),mem_offDiag.mpr ⟨hp,mem,ne.symm⟩,rfl⟩
      simp [T,f,h]
    · intro y hy z hz e
      have ya := (mem_erase.mp hy).2
      have za := (mem_erase.mp hz).2
      have eq : dist p y = dist p z := congrArg Prod.fst e
      have eb : bit (M.side p) (M.side y) = bit (M.side p) (M.side z) := congrArg Prod.snd e
      by_cases sy : M.side p = M.side y <;> by_cases sz : M.side p = M.side z
      · exact same_pin M hp ya za sy sz (maximal y ya) (maximal z za) eq
      · exact (same_cross_disjoint M hp ya za sy sz (maximal y ya) eq).elim
      · exact (same_cross_disjoint M hp za ya sz sy (maximal z za) eq.symm).elim
      · exact cross_pin M hp ya za sy sz (bit_inj sy sz eb) eq
  have size : T.card = (rareDistances A).card*2 := by simp [T]
  rw [card_erase_of_mem hp] at b
  omega

theorem two_rare {A : Finset Plane} (M : Model A) (h : 5 ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  have := pred_card_le_twice_rare M
  omega

/-- Direction-coordinate realization of the model. -/
def model_of_coordinates (A : Finset Plane) (o : Plane)
    (r : Plane → ℝ) (b : Plane → Fin 3) (c s : Fin 3 → ℝ)
    (unit : ∀ i, c i ^ 2 + s i ^ 2 = 1)
    (obtuse : ∀ i j, i ≠ j → c i * c j + s i * s j ≤ 0)
    (nonneg : ∀ x ∈ A, 0 ≤ r x)
    (coords : ∀ x ∈ A, x 0 = o 0 + c (b x) * r x ∧
      x 1 = o 1 + s (b x) * r x) : Model A := by
  refine ⟨r,b,(fun i j => c i * c j + s i * s j),nonneg,obtuse,?_,?_,?_,?_⟩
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
    linear_combination eq + (r x-r y)^2 * unit (b y)
  · intro x y hx hy side
    obtain ⟨x0,x1⟩ := coords x hx
    obtain ⟨y0,y1⟩ := coords y hy
    have eq := Erdos132.PlanarGram.sqDist_coords x y
    rw [Erdos132.PlanarGram.sqDist,x0,x1,y0,y1] at eq
    linear_combination eq + (r x)^2 * unit (b x) + (r y)^2 * unit (b y)

end Erdos132.ThreeObtuseRays

#print axioms Erdos132.ThreeObtuseRays.same_cross_disjoint
#print axioms Erdos132.ThreeObtuseRays.ordered_edges_le_twice
#print axioms Erdos132.ThreeObtuseRays.all_rare
#print axioms Erdos132.ThreeObtuseRays.pred_card_le_twice_rare
#print axioms Erdos132.ThreeObtuseRays.two_rare
#print axioms Erdos132.ThreeObtuseRays.model_of_coordinates
