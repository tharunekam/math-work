import Init.Omega
import Init.Data.Nat.Lemmas

namespace OMA.EricksonBoundary

/-- The primorial cutoff forces enough large-side vertices to carry the
triangle markers, and forces every potential forbidden palette to see every
marker. The assumptions are the integer equations of the construction. -/
theorem triangle_sizes {c m g p N d b L e : Nat}
    (hp : 3 ≤ p) (large : 4*p^2*(N+1) ≤ g) (hd : d < p*N)
    (g_to_c : 2*g ≤ c) (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m)
    (palette : c = p*b+d+1) (division : b = 3*L+e) (extra : e ≤ 5) :
    d ≤ L ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  have ppos : 0 < p := by omega
  have large' : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have hN := Nat.mul_le_mul_right (p*N) hp
  have hp3 := Nat.mul_le_mul_right p hp
  have pd := Nat.mul_lt_mul_of_pos_left hd ppos
  have room : 2*d+2+10*p < m := by omega
  have bd : 3*d+3 ≤ b := by
    apply Nat.le_of_not_lt
    intro hb
    have hle := Nat.mul_le_mul_left p (show b ≤ 3*d+2 by omega)
    have er : p*(3*d+2) = 3*(p*d)+2*p := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl
    omega
  have b3 := Nat.mul_le_mul_right b hp
  have pe := Nat.mul_le_mul_left p extra
  have per : p*5=5*p := Nat.mul_comm _ _
  have total : 3*(p*(L+e)) = p*b+2*(p*e) := by
    rw [division,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    have re : 3*(p*L) = p*(3*L) := by ac_rfl
    omega
  omega

#print axioms triangle_sizes

/-- Recover the triangle division directly from the quotient and the chosen
sieve index. This statement contains all natural-number input expected by the
finite graph transfer apart from the independent divisor exclusions. -/
theorem realize_sieved_marker {c m g p N h : Nat} (hp : 3 ≤ p)
    (large : 4*p^2*(N+1) ≤ g) (g_to_c : 2*g ≤ c)
    (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m) (hN : h < N) :
    let d := (c-1)%p + p*h
    ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
      b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  let r := (c-1)%p
  let d := r+p*h
  change ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
    b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m
  have pos : 0 < p := by omega
  have rlt : r < p := Nat.mod_lt _ pos
  have step := Nat.mul_le_mul_left p (show h+1 ≤ N by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  have dN : d < p*N := by dsimp [d]; omega
  have pN := Nat.mul_le_mul_right (p*N) hp
  have pp := Nat.mul_le_mul_right p hp
  have room : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have dm : d < m := by omega
  let a := (c-1)/p
  have base : r+p*a=c-1 := Nat.mod_add_div _ _
  have le : h ≤ a := by
    apply Nat.le_of_not_lt
    intro bad
    have lt := Nat.mul_lt_mul_of_pos_left bad pos
    have dc : r+p*h < c := by dsimp [d] at dN; omega
    omega
  let b := a-h
  have decomp : a=h+b := by dsimp [b]; omega
  rw [decomp,Nat.mul_add] at base
  have palette : c=p*b+d+1 := by dsimp [d]; omega
  have b3 : 3 ≤ b := by
    apply Nat.le_of_not_lt
    intro bad
    have sm := Nat.mul_le_mul_left p (show b ≤ 2 by omega)
    rw [Nat.mul_comm p 2] at sm
    omega
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  have odd : L%2=1 := by dsimp [L]; omega
  have divn : b=3*L+e := by dsimp [e,L]; omega
  have extra : e ≤ 5 := by dsimp [e,L]; omega
  obtain ⟨markers,fewL,fewR⟩ := triangle_sizes hp large dN g_to_c c_to_m g_to_m palette divn extra
  exact ⟨b,L,e,by dsimp [L]; omega,odd,extra,markers,dm,⟨b,by omega⟩,divn,palette,fewL,fewR⟩

#print axioms realize_sieved_marker

end OMA.EricksonBoundary
