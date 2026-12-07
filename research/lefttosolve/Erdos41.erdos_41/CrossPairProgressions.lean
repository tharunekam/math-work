module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.CrossPairProgressions
open ListTripleBridge

def InTwo (P : Nat → Prop) (s : Nat) : Prop :=
  ∃ a b, P a ∧ P b ∧ a+b=s

private theorem triple_support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ z, z∈[a,b,c] → P z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- Every adjacency in the two-sum set at an old displacement translates
the particular old pair witnessing that displacement. -/
theorem adjacency {P : Nat → Prop} (B : Unique P)
    {a b s t : Nat} (ha : P a) (hb : P b) (different : a≠b)
    (hs : InTwo P s) (ht : InTwo P t) (displacement : s+b=t+a) :
    ∃ y, P y ∧ s=a+y ∧ t=b+y := by
  obtain ⟨u,v,hu,hv,us⟩ := hs
  obtain ⟨w,z,hw,hz,wt⟩ := ht
  have perm := B [a,w,z] [b,u,v] (triple_support ha hw hz)
    (triple_support hb hu hv) rfl rfl (by
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega)
  have mem := perm.mem_iff.mp (show a∈[a,w,z] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h
  · exact False.elim (different h)
  · exact ⟨v,hv,by omega,by omega⟩
  · exact ⟨u,hu,by omega,by omega⟩

/-- A progression in the two-sum set has length at most k+2 whenever
two old sites are separated by k times its positive stride. -/
theorem progression_bound {P : Nat → Prop} (B : Unique P)
    {a b k stride start : Nat} (ha : P a) (hb : P b)
    (hk : 0<k) (positive : 0<stride) (distance : b=a+k*stride) :
    ¬ (∀ i : Nat, i<k+3 → InTwo P (start+i*stride)) := by
  intro full
  have kd : 0<k*stride := Nat.mul_pos hk positive
  have different : a≠b := by omega
  have short (i : Nat) (hi : i<3) : ∃ y, P y ∧ start+i*stride=a+y := by
    have left := full i (by omega)
    have right := full (i+k) (by omega)
    have sums : start+i*stride+b=start+(i+k)*stride+a := by
      rw [Nat.add_mul]
      omega
    obtain ⟨y,hy,h1,_⟩ := adjacency B ha hb different left right sums
    exact ⟨y,hy,h1⟩
  obtain ⟨w,hw,e0⟩ := short 0 (by decide)
  obtain ⟨y,hy,e1⟩ := short 1 (by decide)
  obtain ⟨z,hz,e2⟩ := short 2 (by decide)
  have ew : w+stride=y := by omega
  have ez : (w+stride)+stride=z := by omega
  have hit := rectangle B w (w+stride) 0 stride
    (by simpa only [Nat.add_zero] using hw)
    (by simpa only [ew] using hy)
    (by simpa only [Nat.add_zero,ew] using hy)
    (by simpa only [ez] using hz)
  omega

end Erdos41.CrossPairProgressions
#print axioms Erdos41.CrossPairProgressions.adjacency
#print axioms Erdos41.CrossPairProgressions.progression_bound
