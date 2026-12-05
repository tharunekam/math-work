import Init

namespace MO515077.CongruenceCount

/-- For a determinant-one lift I+nX the linear trace of X and its
quadratic determinant satisfy an exact integral equality. -/
theorem trace_determinant (n a b c d : Int) (hn : n ≠ 0)
    (h : (1+n*a)*(1+n*d) - (n*b)*(n*c) = 1) :
    a+d = -(n*(a*d-b*c)) := by
  have eq : n*((a+d)+n*(a*d-b*c)) = 0 := by
    calc
      _ = ((1+n*a)*(1+n*d)-(n*b)*(n*c))-1 := by grind
      _ = 0 := by rw [h]; decide
  have zero := (Int.mul_eq_zero.mp eq).resolve_left hn
  omega

theorem trace_lift (n a b c d : Int) (hn : n ≠ 0)
    (h : (1+n*a)*(1+n*d) - (n*b)*(n*c) = 1) :
    (1+n*a)+(1+n*d) = 2 - n*n*(a*d-b*c) := by
  have ht := trace_determinant n a b c d hn h
  calc
    _ = 2+n*(a+d) := by grind
    _ = _ := by rw [ht]; grind

/-- The box count can fix k and a first; d is then determined and b,c
are the two signed factors of one explicitly given integer. -/
theorem factor_entries (n a b c d k : Int) (hn : n ≠ 0)
    (h : (1+n*a)*(1+n*d) - (n*b)*(n*c) = 1)
    (hk : a*d-b*c=k) :
    d = -n*k-a ∧ b*c=a*(-n*k-a)-k := by
  have ht := trace_determinant n a b c d hn h
  rw [hk] at ht
  have hd : d = -n*k-a := by grind
  exact ⟨hd, by rw [← hd]; omega⟩

/-- The exceptional quadratic ad=k has at most two possible roots a:
relative to any one root, the sole alternative is −nk−a. -/
theorem zero_factor_roots (n k a x : Int)
    (ha : a*(-n*k-a)=k) (hx : x*(-n*k-x)=k) :
    x=a ∨ x= -n*k-a := by
  have h : (x-a)*(x+a+n*k)=0 := by
    calc
      _ = a*(-n*k-a)-x*(-n*k-x) := by grind
      _ = 0 := by rw [ha,hx]; omega
  rcases Int.mul_eq_zero.mp h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by grind)

/-- A nonzero first factor uniquely specifies the second factor. -/
theorem unique_partner (b c e : Int) (hb : b ≠ 0) (h : b*c=b*e) : c=e := by
  have hz : b*(c-e)=0 := by
    calc
      _ = b*c-b*e := by grind
      _ = 0 := by rw [h]; omega
  have z := (Int.mul_eq_zero.mp hz).resolve_left hb
  omega

#print axioms trace_determinant
#print axioms trace_lift
#print axioms factor_entries
#print axioms zero_factor_roots
#print axioms unique_partner

end MO515077.CongruenceCount
