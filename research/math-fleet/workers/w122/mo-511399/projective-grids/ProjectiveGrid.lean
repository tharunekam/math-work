import Init.Data.Int.Lemmas

namespace W122.ProjectiveGrid

def errorTerm (a b x y M N : Int) : Int :=
  N*(1+a*x)*(1+b*y)-M*(1+b*x)*(1+a*y)

def coefficient (a x M N : Int) : Int := N-(M-N)*a*x

theorem factorIdentity (a b x y M N : Int) :
    (coefficient a x M N*b-M*a)*(coefficient a x M N*y-M*x)
      - N*(M-N)*(1+a*x)^2 = coefficient a x M N*errorTerm a b x y M N := by
  unfold coefficient errorTerm
  grind

private theorem firstIdentity (a b x y M N : Int) :
    (coefficient a x M N*b-M*a)*(y-x)-(M-N)*(1+a*x)*(1+b*x)
      = errorTerm a b x y M N := by
  unfold coefficient errorTerm
  grind

private theorem pos_of_product {a b : Int} (hb : 0 < b) (h : 0 < a*b) : 0 < a := by
  apply Classical.byContradiction
  intro hn
  have t := Int.mul_nonneg (show 0≤-a by omega) (show 0≤b by omega)
  have e : -a*b= -(a*b) := by grind
  omega

theorem finitelyManyOuterParameters (a b x y M N : Int)
    (ha : 0<a) (hb : a<b) (hx : 0<x) (hy : x<y) (hn : 0<N) (hd : N<M)
    (cross : N*(1+a*x)*(1+b*y)=M*(1+b*x)*(1+a*y)) :
    (M-N)*a*x<N ∧ 0<coefficient a x M N*b-M*a ∧
      0<coefficient a x M N*y-M*x ∧
      (coefficient a x M N*b-M*a)*(coefficient a x M N*y-M*x)=N*(M-N)*(1+a*x)^2 := by
  have err : errorTerm a b x y M N=0 := by unfold errorTerm; omega
  have swap : errorTerm x y a b M N=0 := by
    unfold errorTerm at *
    grind
  have ax := Int.mul_pos ha hx
  have bx := Int.mul_pos (show 0<b by omega) hx
  have ay := Int.mul_pos ha (show 0<y by omega)
  have first := firstIdentity a b x y M N
  have second := firstIdentity x y a b M N
  have kswap : coefficient x a M N=coefficient a x M N := by unfold coefficient; grind
  rw [kswap] at second
  have rp := Int.mul_pos (Int.mul_pos (show 0<M-N by omega) (show 0<1+a*x by omega))
    (show 0<1+b*x by omega)
  have bpos : 0<coefficient a x M N*b-M*a := pos_of_product (show 0<y-x by omega) (by omega)
  have rp' := Int.mul_pos (Int.mul_pos (show 0<M-N by omega) (show 0<1+x*a by grind))
    (show 0<1+y*a by grind)
  have ypos : 0<coefficient a x M N*y-M*x := pos_of_product (show 0<b-a by omega) (by omega)
  have ma := Int.mul_pos (show 0<M by omega) ha
  have kpos : 0<coefficient a x M N := pos_of_product (show 0<b by omega) (by omega)
  have fact := factorIdentity a b x y M N
  rw [err] at fact
  exact ⟨by unfold coefficient at kpos; omega,bpos,ypos,by grind⟩

#print axioms finitelyManyOuterParameters
end W122.ProjectiveGrid
