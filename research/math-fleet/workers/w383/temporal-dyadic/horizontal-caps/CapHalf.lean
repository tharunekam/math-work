prelude
import CapPotential

namespace Rule30CapHalf
open Rule30BlackWitness (Orbit Law)
open Rule30CapDepth (depth LeftCone)
open Rule30CapCounts (total whiteValue)
open Rule30CapBalance (distance Anchored)

def Half (f : Nat→Nat) : Prop := ∀k : Nat, ∃N, ∀n,N≤n →
  k*n≤2*k*f n+n ∧ 2*k*f n≤k*n+n

def Small (d : Nat→Nat) : Prop := ∀k : Nat, ∃N, ∀n,N≤n → k*d n≤n

private theorem move (f g d : Nat→Nat) (eq:∀n,g n=f n+d n) (small:Small d) :
    Half f ↔ Half g := by
  constructor <;> intro h k
  · obtain ⟨N,nN⟩:=h (2*k)
    obtain ⟨M,nM⟩:=small (4*k)
    refine ⟨max N M,?_⟩
    intro n large
    obtain ⟨low,high⟩:=nN n (by omega)
    have extra:=nM n (by omega)
    rw [eq n]
    simp only [Nat.mul_add,Nat.mul_assoc] at low high extra ⊢
    omega
  · obtain ⟨N,nN⟩:=h (2*k)
    obtain ⟨M,nM⟩:=small (4*k)
    refine ⟨max N M,?_⟩
    intro n large
    obtain ⟨low,high⟩:=nN n (by omega)
    have extra:=nM n (by omega)
    rw [eq n] at low high
    simp only [Nat.mul_add,Nat.mul_assoc] at low high extra ⊢
    omega

private theorem small_distance_of_white (x : Orbit) (law:Law x) (anchor:Anchored x)
    (half:Half (total (fun t=>whiteValue (x t 0)))) : Small (distance x) := by
  intro k
  obtain ⟨N,good⟩:=half (2*k+1)
  refine ⟨N,?_⟩
  intro n hn
  let d:=distance x n
  have low:=(good n hn).1
  have high:=(good (n+d) (by omega)).2
  change 2*(2*k+1)*total (fun t=>whiteValue (x t 0)) (n+distance x n)≤
      (2*k+1)*(n+distance x n)+(n+distance x n) at high
  rw [Rule30CapPotential.flat_prefix x law anchor n] at high
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at low high
  omega

private theorem small_depth_of_total (K : Nat→Nat) (half:Half (total K)) : Small K := by
  intro k
  obtain ⟨N,good⟩:=half (2*k)
  refine ⟨max N (2*k+1),?_⟩
  intro n hn
  have low:=(good n (by omega)).1
  have high:=(good (n+1) (by omega)).2
  change 2*(2*k)*(total K n+K n)≤(2*k)*(n+1)+(n+1) at high
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at low high
  omega

private theorem small_distance_of_depth (x : Orbit) (law:Law x) (cone:LeftCone x)
    (anchor:Anchored x) (small:Small (depth x)) : Small (distance x) := by
  intro k
  obtain ⟨M,good⟩:=small k
  refine ⟨k*M,?_⟩
  intro n hn
  apply Rule30CapPotential.distance_of_past x law cone anchor k n n
  intro a ha
  by_cases late:M≤a
  · have bound:=good a late
    omega
  · have bound:depth x a≤a:=Rule30CapDepth.cut_le _ _
    exact Nat.le_trans (Nat.mul_le_mul_left k (show depth x a≤M by omega)) hn

/-- The exact raw horizontal-depth census and the genuine white center census
have limiting proportion one half simultaneously. -/
theorem half_iff_raw (x : Orbit) (law:Law x) (cone:LeftCone x) (anchor:Anchored x) :
    Half (total (fun t=>whiteValue (x t 0))) ↔ Half (total (depth x)) := by
  have eq:=Rule30CapBalance.prefix_balance x law cone anchor
  constructor
  · intro h
    exact (move _ _ _ eq (small_distance_of_white x law anchor h)).1 h
  · intro h
    exact (move _ _ _ eq (small_distance_of_depth x law cone anchor (small_depth_of_total _ h))).2 h

end Rule30CapHalf
#print axioms Rule30CapHalf.half_iff_raw
