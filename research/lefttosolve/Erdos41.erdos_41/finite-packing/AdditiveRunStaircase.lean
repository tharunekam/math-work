module
prelude
public import AdditiveGrid2048
public import AdditiveRunExtraction

@[expose] public section
namespace Erdos41.AdditiveRunStaircase

/-- The floor scale gives the full staircase lower bound, already starting
at the first admissible dilation of the finite grid. -/
theorem exact_prefix (B s : Nat) (den : 0<B+s) (P : Nat → Prop)
    (shells : ∀t,0<t → ∃i,0<i ∧ i≤t*B ∧ ∀j,i≤j → j≤i+t*s → P j)
    (N : Nat) (start : B+s≤N) :
    ∃i,0<i ∧ i+(N/(B+s))*s≤N ∧ ∀j,i≤j → j≤i+(N/(B+s))*s → P j := by
  let t := N/(B+s)
  have pos : 0<t := (Nat.le_div_iff_mul_le den).2 (by simpa only [Nat.one_mul] using start)
  obtain ⟨i,ip,upper,run⟩ := shells t pos
  have available : t*B+t*s≤N := by
    rw [←Nat.mul_add]
    exact Nat.div_mul_le_self N (B+s)
  exact ⟨i,ip,Nat.le_trans (Nat.add_le_add_right upper _) available,run⟩

theorem every_prefix (image : Nat → Nat) (ordered : ∀i j,i≤j → image i≤image j)
    (inj : ∀i j,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,image i=x))
    (N : Nat) (long : 35202141973725≤N) :
    ∃i,0<i ∧ i+(N/35202141973725)*17769884893≤N ∧
        ∀j,i≤j → j≤i+(N/35202141973725)*17769884893 → j^3<image j := by
  have width : (2:Nat)^45+17769884893=35202141973725 := by decide +kernel
  have enough : 2^45+17769884893≤N := by rw [width]; exact long
  rw [←width]
  apply exact_prefix (2^45) 17769884893 (by decide) (fun j => j^3<image j) _ N enough
  intro t ht
  obtain ⟨i,lo,hi,spike⟩ := AdditiveGrid2048.displaced t ht image inj unique
  exact ⟨i,lo,hi,AdditiveRunExtraction.interval image ordered i _ spike⟩

end Erdos41.AdditiveRunStaircase
#print axioms Erdos41.AdditiveRunStaircase.every_prefix
#print axioms Erdos41.AdditiveRunStaircase.exact_prefix
