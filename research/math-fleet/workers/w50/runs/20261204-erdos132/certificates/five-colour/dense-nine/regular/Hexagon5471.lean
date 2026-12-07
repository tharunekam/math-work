import HeptagonCycle
import HexagonCircle

namespace Erdos132.HexagonCircle
open Finset ComplexConjugate Erdos132.HeptagonAxis

/-- The 5471 catalogue entry is a six-cycle around a central site. -/
def graph5471 (i j : Fin 7) : Nat :=
  match i.val,j.val with
  | 0, 0 => 3
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 0
  | 0, 6 => 0
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 1
  | 1, 3 => 2
  | 1, 4 => 2
  | 1, 5 => 0
  | 1, 6 => 0
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 3
  | 2, 3 => 0
  | 2, 4 => 0
  | 2, 5 => 2
  | 2, 6 => 2
  | 3, 0 => 0
  | 3, 1 => 2
  | 3, 2 => 0
  | 3, 3 => 3
  | 3, 4 => 2
  | 3, 5 => 1
  | 3, 6 => 0
  | 4, 0 => 0
  | 4, 1 => 2
  | 4, 2 => 0
  | 4, 3 => 2
  | 4, 4 => 3
  | 4, 5 => 0
  | 4, 6 => 1
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 2
  | 5, 3 => 1
  | 5, 4 => 0
  | 5, 5 => 3
  | 5, 6 => 2
  | 6, 0 => 0
  | 6, 1 => 0
  | 6, 2 => 2
  | 6, 3 => 0
  | 6, 4 => 1
  | 6, 5 => 2
  | 6, 6 => 3
  | _, _ => 3

def ringOrder (i : Fin 6) : Fin 7 :=
  match i.val with
  | 0 => 1
  | 1 => 5
  | 2 => 4
  | 3 => 2
  | 4 => 3
  | 5 => 6
  | _ => 1

private theorem ring_inj : Function.Injective ringOrder := by
  exact (by decide +kernel : ∀ a b : Fin 6, ringOrder a=ringOrder b → a=b)
private theorem ring_ne : ∀ i : Fin 6, ringOrder i≠0 := by decide +kernel
private theorem ring_radius : ∀ i : Fin 6, graph5471 (ringOrder i) 0=0 := by decide +kernel
private theorem ring_step : ∀ i : Fin 6, graph5471 (ringOrder (i+1)) (ringOrder i)=0 := by decide +kernel
private theorem ring_adjacent : ∀ i : Fin 6, ringOrder (i+1)≠ringOrder i := by decide +kernel
private theorem ring_covers : ∀ j : Fin 7, j=0 ∨ ∃ i : Fin 6, ringOrder i=j := by decide +kernel
private theorem tags : ∀ i j : Fin 6, i≠j →
       graph5471 (ringOrder i) (ringOrder j)=0 ∨ graph5471 (ringOrder i) (ringOrder j)=1 ∨
       graph5471 (ringOrder i) (ringOrder j)=2 := by decide +kernel

private def cyc (n : ℕ) : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
private theorem next (k : ℕ) : cyc (k+1)=cyc k+1 := by
  apply Fin.ext
  change (k+1)%6=(k%6+1)%6
  omega

private theorem six_angles (z : ℂ) (unit : Complex.normSq z=1) (side : Complex.normSq (1-z)=1) :
    z^3= -1 ∧ Complex.normSq (1-z^2)=3 := by
  have nz : z≠0 := by intro e; simp [e] at unit
  have tr : z+z⁻¹=1 := by
    have s := normalized_chord 1 z (by simp) unit
    rw [side] at s
    simp at s
    linear_combination s
  have z2 : z^2=z-1 := by
    field_simp [nz] at tr
    linear_combination tr
  have z3 : z^3= -1 := by linear_combination (z+1)*z2
  refine ⟨z3,?_⟩
  have ut : Complex.normSq (z^2)=1 := by simp [unit]
  have q := normalized_chord 1 (z^2) (by simp) ut
  have trace2 : z^2+(z^2)⁻¹= -1 := by
    calc z^2+(z^2)⁻¹ = (z+z⁻¹)^2-2 := by field_simp [nz] <;> ring
         _ = -1 := by rw [tr]; norm_num
  have finish : (Complex.normSq (1-z^2):ℂ)=3 := by
    simp only [one_div,div_one] at q
    linear_combination q-trace2
  exact_mod_cast finish

/-- In every realization of the seven sites, any point has at most two spokes
of catalogue colour one, including spokes from a point outside the model. -/
theorem colour_one_degree (f : Fin 7 → ℂ) (injective : Function.Injective f)
    (length : Nat → ℝ) (matches : ∀ i j : Fin 7, i≠j →
        Complex.normSq (f i-f j)=length (graph5471 i j)) (x : ℂ) :
   ((univ : Finset (Fin 7)).filter (fun i => Complex.normSq (x-f i)=length 1)).card≤2 := by
  classical
  let o := f 0
  let w := f (ringOrder 0)-o
  have wn : w≠0 := sub_ne_zero.mpr (injective.ne (ring_ne 0))
  have wn' : Complex.normSq w≠0 := fun e => wn (Complex.normSq_eq_zero.mp e)
  let g := fun i : Fin 7 => (f i-o)/w
  let val := fun c => length c/Complex.normSq w
  have ginj : Function.Injective g := by
    intro i j eq
    exact injective (sub_left_inj.mp ((div_left_inj' wn).mp eq))
  have g0 : g 0=0 := by simp [g,o]
  have g1 : g (ringOrder 0)=1 := div_self wn
  have delta (i j : Fin 7) (ne : i≠j) :
      Complex.normSq (g i-g j)=val (graph5471 i j) := by
    have d : g i-g j=(f i-f j)/w := by dsimp [g]; rw [←sub_div]; ring
    rw [d,map_div₀,matches i j ne]
  have v0 : val 0=1 := by
    have e := delta _ _ (ring_ne 0)
    rw [g1,g0,ring_radius] at e
    simpa using e.symm
  let v := fun n : ℕ => g (ringOrder (cyc n))
  have unit (k : ℕ) : Complex.normSq (v k)=1 := by
    have e := delta _ _ (ring_ne (cyc k))
    simpa [v,g0,ring_radius,v0] using e
  have side (k : ℕ) : Complex.normSq (v (k+1)-v k)=1 := by
    have e := delta _ _ (ring_adjacent (cyc k))
    simpa [v,next,ring_step,v0] using e
  have skip (k : ℕ) : v k≠v (k+2) := by
    intro e
    have h := congrArg Fin.val (ring_inj (ginj e))
    change k%6=(k+2)%6 at h
    omega
  have initial : v 0=1 := g1
  have powers := unit_cycle_is_rotation v initial unit (fun k => (side k).trans (side 0).symm) skip
  have first : Complex.normSq (1-v 1)=1 := by
    have e := side 0
    rw [initial] at e
    rw [←neg_sub (v 1) 1]
    simpa using e
  obtain ⟨opp,diag⟩ := six_angles (v 1) (unit 1) first
  have v1 : val 1=4 := by
    have e := delta (ringOrder 0) (ringOrder 3) (by decide)
    change Complex.normSq (v 0-v 3)=val 1 at e
    rw [initial,powers 3,opp] at e
    norm_num [Complex.normSq_apply] at e
    exact e.symm
  have v2 : val 2=3 := by
    have e := delta (ringOrder 0) (ringOrder 2) (by decide)
    change Complex.normSq (v 0-v 2)=val 2 at e
    rw [initial,powers 2,diag] at e
    exact e.symm
  let C := (univ : Finset (Fin 6)).image (fun i => g (ringOrder i))
  have U : ∀ a∈C, Complex.normSq a=1 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    simpa [v,cyc,Nat.mod_eq_of_lt i.isLt] using unit i.val
  have F : ∀ a∈C, ∀ b∈C, a≠b → 4*Complex.normSq (a-b)≠15 := by
    intro a ha b hb ab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have ne : i≠j := fun eq => ab (congrArg (fun v => g (ringOrder v)) eq)
    rw [delta _ _ (ring_inj.ne ne)]
    rcases tags i j ne with z|one|two
    · rw [z,v0]; norm_num
    · rw [one,v1]; norm_num
    · rw [two,v2]; norm_num
  let y := (x-o)/w
  let N := (univ : Finset (Fin 7)).filter (fun i => Complex.normSq (x-f i)=length 1)
  have subset : N.image g ⊆ (insert 0 C).filter (fun a => Complex.normSq (y-a)=4) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have h := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨?_,?_⟩
    · rcases ring_covers i with eq|⟨j,eq⟩
      · simp [eq,g0]
      · exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,congrArg g eq⟩)
    · have diff : y-g i=(x-f i)/w := by dsimp [y,g]; rw [←sub_div];ring
      rw [diff,map_div₀,h]
      exact v1
  calc N.card = (N.image g).card := (card_image_of_injective _ ginj).symm
       _ ≤ _ := (card_le_card subset).trans (diameter_degree C U F y)

end Erdos132.HexagonCircle
#print axioms Erdos132.HexagonCircle.colour_one_degree
