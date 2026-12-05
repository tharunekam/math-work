import Init
namespace SixInputs.ChordBounds

noncomputable def F (S T P t s r : Rat) :=
  (T-(t*s+t*r+s*r))^2-4*(S+t+s+r)*(P+t*s*r)

theorem symmetric₁ (S T P t s r : Rat) : F S T P t s r=F S T P s t r := by
  unfold F
  grind

theorem symmetric₂ (S T P t s r : Rat) : F S T P t s r=F S T P t r s := by
  unfold F
  grind

theorem decreasing (S T P t s i j : Rat) (hS:0≤S) (hT:3≤T) (hP:0<P)
    (ht:0≤t) (ht':t≤1) (hs:0≤s) (hs':s≤1) (hi:0≤i) (hij:i<j) (hj:j≤1) :
    F S T P t s j < F S T P t s i := by
  have ts0 := Rat.mul_nonneg ht hs
  have ts1 : t*s≤1 := by
    have := Rat.mul_nonneg ht (show 0≤1-s by grind)
    grind
  have tj1 : t*j≤1 := by
    have := Rat.mul_nonneg ht (show 0≤1-j by grind)
    grind
  have sj1 : s*j≤1 := by
    have := Rat.mul_nonneg hs (show 0≤1-j by grind)
    grind
  have ts := Rat.add_nonneg ht hs
  have d := Rat.mul_nonneg ts (show 0≤j-i by grind)
  have hleft : 0≤T-(t*s+t*j+s*j) := by grind
  have hsum : 0≤(T-(t*s+t*i+s*i))+(T-(t*s+t*j+s*j)) := by
    have eq : (t+s)*(j-i)=t*j+s*j-(t*i+s*i) := by grind
    grind
  have hsquare := Rat.mul_nonneg hsum d
  have hmore := Rat.mul_nonneg ts0 (show 0≤S+t+s+i+j by grind)
  have hprod := Rat.mul_pos (show 0<j-i by grind) (show 0<P+t*s*(S+t+s+i+j) by grind)
  have expansion : F S T P t s i - F S T P t s j =
      ((T-(t*s+t*i+s*i))+(T-(t*s+t*j+s*j)))*((t+s)*(j-i)) +
        4*((j-i)*(P+t*s*(S+t+s+i+j))) := by unfold F; grind
  grind

theorem nonincreasing (S T P t s i j : Rat) (hS:0≤S) (hT:3≤T) (hP:0<P)
    (ht:0≤t) (ht':t≤1) (hs:0≤s) (hs':s≤1) (hi:0≤i) (hij:i≤j) (hj:j≤1) :
    F S T P t s j ≤ F S T P t s i := by
  by_cases e : i=j
  · subst j; grind
  · have := decreasing S T P t s i j hS hT hP ht ht' hs hs' hi (by grind) hj
    grind

theorem brackets (S T P t s r : Rat) (hS:0≤S) (hT:3≤T) (hP:0<P)
    (hr:0<r) (hrs:r<s) (hst:s<t) (ht:t≤1) (h:F S T P t s r=0) :
    0<F S T P t 0 0 ∧ F S T P t t t<0 ∧ 0<F S T P t s 0 ∧ F S T P t s s<0
      ∧ F S T P 1 1 1<0 := by
  have d₁ := decreasing S T P t s 0 r hS hT hP (by grind) ht (by grind) (by grind)
    (by grind) hr (by grind)
  have d₂ := decreasing S T P t s r s hS hT hP (by grind) ht (by grind) (by grind)
    (by grind) hrs (by grind)
  have d₃ := decreasing S T P t 0 0 s hS hT hP (by grind) ht (by grind) (by grind)
    (by grind) (by grind) (by grind)
  have d₄ := decreasing S T P t s s t hS hT hP (by grind) ht (by grind) (by grind)
    (by grind) hst ht
  have d₅ := decreasing S T P t t s t hS hT hP (by grind) ht (by grind) ht (by grind) hst ht
  have e₁ := symmetric₂ S T P t s 0
  have e₂ := symmetric₂ S T P t s t
  have d₆ := nonincreasing S T P t t t 1 hS hT hP (by grind) ht (by grind) ht
    (by grind) ht (by grind)
  have d₇ := nonincreasing S T P t 1 t 1 hS hT hP (by grind) ht (by grind) (by grind)
    (by grind) ht (by grind)
  have d₈ := nonincreasing S T P 1 1 t 1 hS hT hP (by grind) (by grind) (by grind) (by grind)
    (by grind) ht (by grind)
  have e₃ := symmetric₂ S T P t t 1
  have e₄ := symmetric₁ S T P t 1 1
  have e₅ := symmetric₂ S T P 1 t 1
  grind

theorem shifted (u v w : Rat) :
    F (u+v+w) (u*v+u*w+v*w) (u*v*w) 1 1 1 =
      ((v+1)-(u+1))^2*(w+1)^2-2*(u+1)*(v+1)*((u+1)+(v+1))*(w+1)
        +((u+1)*(v+1))^2 := by unfold F; grind

theorem limit_marks (u v w : Int) (hu:0<u) (huv:u<v) (hvw:v<w)
    (h:(v-u)^2*w^2-2*u*v*(u+v)*w+(u*v)^2<0) :
    v<4*u ∧ (v-u)^2*w<4*u*v^2 := by
  have ve : 0<v := by omega
  have we : 0<w := by omega
  have square : 0≤(v-u)^2 := by
    have := Int.mul_nonneg (by omega : 0≤v-u) (by omega : 0≤v-u); grind
  have square₂ : 0≤(w-v)^2 := by
    have := Int.mul_nonneg (by omega : 0≤w-v) (by omega : 0≤w-v); grind
  have square₃ : 0≤(u*v)^2 := by
    have t := Int.mul_nonneg (by omega : 0≤u) (by omega : 0≤v)
    have := Int.mul_nonneg t t; grind
  constructor
  · apply Classical.byContradiction
    intro bad
    have e₁ := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤v) (by omega : 0≤v))
      (by omega : 0≤v)) (by omega : 0≤v-4*u)
    have e₂ := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤v) (by omega : 0≤v))
      (by omega : 0≤v-3*u)) (by omega : 0≤w-v)
    have e₃ := Int.mul_nonneg square square₂
    grind
  · apply Classical.byContradiction
    intro bad
    have e₁ := Int.mul_nonneg (by omega : 0≤(v-u)^2*w-4*u*v^2) (by omega : 0≤w)
    have e₂ := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤u) (by omega : 0≤v))
      (by omega : 0≤v-u)) (by omega : 0≤w)
    grind

#print axioms decreasing
#print axioms brackets
#print axioms shifted
#print axioms limit_marks
end SixInputs.ChordBounds
