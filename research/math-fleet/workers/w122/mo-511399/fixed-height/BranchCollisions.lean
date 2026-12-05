namespace W122.BranchCollisions

def A (p s : Int) := (p+1)^2*((2*p+1)*s-2)
def B (p s : Int) := 2*(p+2-s*(p+1)^2)
def d (p s : Int) := s*(p+1)^2-2

theorem same_root_identity (p s x : Int) :
    A p s*(x-1)-p*((1-B p s)*x-1) = (d p s-p)*(x-(2*p+1)) := by
  unfold A B d; grind

theorem reversed_root_identity (p s x : Int) :
    A p s*(x-1)+p*B p s*x = d p s*(x-(2*p+1))+2*p^2 := by
  unfold A B d; grind

theorem cannot_divide {d n : Int} (hn : 0<n) (h1 : n<d) (h2 : d<2*n) : ¬d ∣ 2*n := by
  rintro ⟨k,hk⟩
  have hd : 0 ≤ d := by omega
  by_cases hsmall : k ≤ 1
  · have h := Int.mul_le_mul_of_nonneg_left hsmall hd
    omega
  · have hbig : 2 ≤ k := by omega
    have h := Int.mul_le_mul_of_nonneg_left hbig hd
    omega

theorem larger_cannot_divide {d n : Int} (hn : 0<n) (hd : n<d) : ¬d ∣ n := by
  rintro ⟨k,hk⟩
  have hd0 : 0 ≤ d := by omega
  by_cases hsmall : k ≤ 0
  · have h := Int.mul_le_mul_of_nonneg_left hsmall hd0
    omega
  · have hone : 1 ≤ k := by omega
    have h := Int.mul_le_mul_of_nonneg_left hone hd0
    omega

theorem no_integer_collision {p s : Int} (hp : 2≤p) (hs : 1≤s) : ¬ d p s ∣ 2*p^2 := by
  have hp0 : 0<p := by omega
  have hpos : 0<p*p := Int.mul_pos hp0 hp0
  have hp2 : 0<p^2 := by grind
  by_cases one : s=1
  · subst s
    have h : 0<(p-1)*(p-1) := Int.mul_pos (by omega) (by omega)
    apply cannot_divide hp2
    · unfold d; grind
    · unfold d; grind
  · have hs2 : 2≤s := by omega
    have h2 : 0≤(p+1)*(p+1) := Int.mul_nonneg (by omega) (by omega)
    have left := Int.mul_le_mul_of_nonneg_right hs2 h2
    apply larger_cannot_divide (by omega)
    unfold d; grind

#print axioms same_root_identity
#print axioms reversed_root_identity
#print axioms cannot_divide
#print axioms larger_cannot_divide
#print axioms no_integer_collision
end W122.BranchCollisions
