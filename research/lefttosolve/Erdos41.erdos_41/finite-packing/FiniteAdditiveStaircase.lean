module
prelude
public import AdditiveGrid2048

@[expose] public section
namespace Erdos41.FiniteAdditiveStaircase
open AdditiveGrid2048 (grid endpoints separates)

theorem local_peak (t : Nat) (positive : 0<t) (a : Nat → Nat)
    (inj : ∀i j,0<i → i≤t*2^45 → 0<j → j≤t*2^45 → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,0<i ∧ i≤t*2^45 ∧ a i=x)) :
    ∃i,0<i ∧ i≤t*2^45 ∧ (i+t*17769884893)^3<a i := by
  have hit := grid.offsetViolation 1 1 t (t^3) positive (Nat.pow_pos positive)
    (by decide) (by decide) rfl separates a
    (by simpa only [endpoints.1,endpoints.2.1,Nat.mul_zero] using inj)
    (by simpa only [endpoints.1,endpoints.2.1,Nat.mul_zero] using unique)
  simpa only [endpoints.1,endpoints.2.1,endpoints.2.2,Nat.mul_zero,Nat.one_mul] using hit

/-- A positive-rank finite row carries a whole run of unit-cubic failures.
Only the sites at ranks at most N enter the assertion. -/
theorem finite_row (N : Nat) (large : 35202141973725≤N) (a : Nat → Nat)
    (up : ∀i j,0<i → i≤j → j≤N → a i≤a j)
    (inj : ∀i j,0<i → i≤N → 0<j → j≤N → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,0<i ∧ i≤N ∧ a i=x)) :
    ∃i,0<i ∧ i+N/35202141973725*17769884893≤N ∧
       ∀j,i≤j → j≤i+N/35202141973725*17769884893 → j^3<a j := by
  let t := N/35202141973725
  have pos : 0<t := (Nat.le_div_iff_mul_le (by decide : 0<35202141973725)).2
    (by simpa only [Nat.one_mul] using large)
  have width : (2:Nat)^45+17769884893=35202141973725 := by decide +kernel
  have budget : t*2^45+t*17769884893≤N := by
    rw [←Nat.mul_add,width]
    exact Nat.div_mul_le_self N _
  have contained : t*2^45≤N := Nat.le_trans (Nat.le_add_right _ _) budget
  have support (x : Nat) (mem : ∃i,0<i ∧ i≤t*2^45 ∧ a i=x) : ∃i,0<i ∧ i≤N ∧ a i=x := by
    obtain ⟨i,lo,hi,e⟩ := mem
    exact ⟨i,lo,Nat.le_trans hi contained,e⟩
  have localB : ListTripleBridge.Unique (fun x => ∃i,0<i ∧ i≤t*2^45 ∧ a i=x) :=
    fun xs ys hx hy nx ny e => unique xs ys (fun x h => support x (hx x h))
      (fun x h => support x (hy x h)) nx ny e
  obtain ⟨i,ip,hi,peak⟩ := local_peak t pos a
    (fun i j li ui lj uj => inj i j li (Nat.le_trans ui contained) lj (Nat.le_trans uj contained)) localB
  have room := Nat.le_trans (Nat.add_le_add_right hi (t*17769884893)) budget
  refine ⟨i,ip,room,?_⟩
  intro j ij bound
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left bound 3)
    (Nat.lt_of_lt_of_le peak (up i j ip ij (Nat.le_trans bound room)))

end Erdos41.FiniteAdditiveStaircase
#print axioms Erdos41.FiniteAdditiveStaircase.local_peak
#print axioms Erdos41.FiniteAdditiveStaircase.finite_row
