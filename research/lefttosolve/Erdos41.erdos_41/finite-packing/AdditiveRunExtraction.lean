module
prelude
public import Init

@[expose] public section
namespace Erdos41.AdditiveRunExtraction

/-- Monotonicity turns an additive displacement in the cubic test into
a whole interval of ranks exceeding their ordinary cubic deadlines. -/
theorem interval (image : Nat → Nat) (ordered : ∀i j,i≤j → image i≤image j)
    (i s : Nat) (large : (i+s)^3<image i) :
    ∀j,i≤j → j≤i+s → j^3<image j := by
  intro j lo hi
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hi 3) large)
    (ordered i j lo)

/-- Convert uniformly dilatable additive obstructions into an explicit
contiguous density in every sufficiently long initial interval. -/
theorem prefix_block (B s D : Nat) (total_pos : 0<B+s) (den_pos : 0<D)
    (ratio : 65*(B+s)≤64*D*s) (P : Nat → Prop)
    (shells : ∀t,0<t → ∃i,0<i ∧ i≤t*B ∧ ∀j,i≤j → j≤i+t*s → P j)
    (N : Nat) (long : 64*(B+s)≤N) :
    ∃i,0<i ∧ i+N/D≤N ∧ ∀j,i≤j → j≤i+N/D → P j := by
  let t := N/(B+s)
  have many : 64≤t := (Nat.le_div_iff_mul_le total_pos).2 long
  have span : 64*N≤64*(D*(t*s)) := by
    calc 64*N ≤ 64*((B+s)*(t+1)) :=
           Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_mul_div_succ N total_pos))
         _ = (64*(t+1))*(B+s) := by ac_rfl
         _ ≤ (65*t)*(B+s) := Nat.mul_le_mul_right _ (by omega)
         _ = (65*(B+s))*t := by ac_rfl
         _ ≤ (64*D*s)*t := Nat.mul_le_mul_right _ ratio
         _ = 64*(D*(t*s)) := by ac_rfl
  have shrunk : N≤D*(t*s) :=
    Nat.le_of_mul_le_mul_left span (by decide)
  have fit : N/D≤t*s := by
    apply Nat.le_of_mul_le_mul_right (c:=D) _ den_pos
    calc N/D*D ≤ N := Nat.div_mul_le_self N D
         _ ≤ D*(t*s) := shrunk
         _ = t*s*D := Nat.mul_comm _ _
  have room : t*B+t*s≤N := by
    rw [←Nat.mul_add]
    exact Nat.div_mul_le_self N (B+s)
  obtain ⟨i,positive,upper,good⟩ := shells t (by omega)
  exact ⟨i,positive,by omega,fun j lo hi => good j lo (by omega)⟩

/-- An additive obstruction that holds after arbitrary shifts of the rank
origin forces long runs in every sufficiently large multiplicative window. -/
theorem moving (B s r L : Nat) (spos : 0<s)
    (ratio : (64*(r+1)+1)*(B+s)≤64*L*s)
    (image : Nat → Nat) (ordered : ∀i j,i≤j → image i≤image j)
    (shells : ∀m t,0<t → ∃i,0<i ∧ i≤t*B ∧ (i+t*s)^3<image (m+i))
    (m : Nat) (large : 64*s≤m) :
    ∃u,m<u ∧ u+r*m≤L*m ∧ ∀j,u≤j → j≤u+r*m → j^3<image j := by
  let t := ((r+1)*m)/s+1
  have tp : 0<t := Nat.zero_lt_succ _
  have hi : t*s≤(r+1)*m+s := by
    unfold t
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ s) _
  have lo : (r+1)*m≤t*s := by
    rw [Nat.mul_comm t s]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ spos)
  have rounded : 64*(t*s)≤(64*(r+1)+1)*m := by
    calc 64*(t*s) ≤ 64*((r+1)*m+s) := Nat.mul_le_mul_left _ hi
         _ = (64*(r+1))*m+64*s := by rw [Nat.mul_add,Nat.mul_assoc]
         _ ≤ (64*(r+1))*m+m := Nat.add_le_add_left large _
         _ = (64*(r+1)+1)*m := by rw [Nat.add_mul,Nat.one_mul]
  have wide : (64*s)*(t*(B+s))≤(64*s)*(L*m) := by
    calc (64*s)*(t*(B+s)) = (64*(t*s))*(B+s) := by ac_rfl
         _ ≤ ((64*(r+1)+1)*m)*(B+s) := Nat.mul_le_mul_right _ rounded
         _ = ((64*(r+1)+1)*(B+s))*m := by ac_rfl
         _ ≤ (64*L*s)*m := Nat.mul_le_mul_right _ ratio
         _ = (64*s)*(L*m) := by ac_rfl
  have window : t*(B+s)≤L*m := Nat.le_of_mul_le_mul_left wide (Nat.mul_pos (by decide) spos)
  obtain ⟨i,ip,ir,spike⟩ := shells m t tp
  have room : m+i+r*m≤i+t*s := by rw [Nat.add_mul,Nat.one_mul] at lo; omega
  have endFit : i+t*s≤L*m := by
    rw [Nat.mul_add] at window
    omega
  refine ⟨m+i,by omega,by omega,?_⟩
  intro j low high
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : j≤i+t*s) 3) spike)
    (ordered _ _ low)

/-- Scalar cutoff for the additive 481,636-pair certificate. -/
theorem thousand :
    65*((2:Nat)^120+2^120/960)≤64*1000*(2^120/960) := by decide +kernel

end Erdos41.AdditiveRunExtraction
#print axioms Erdos41.AdditiveRunExtraction.interval
#print axioms Erdos41.AdditiveRunExtraction.prefix_block
#print axioms Erdos41.AdditiveRunExtraction.thousand
#print axioms Erdos41.AdditiveRunExtraction.moving
