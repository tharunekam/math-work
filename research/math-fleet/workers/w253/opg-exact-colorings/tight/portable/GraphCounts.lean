import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erickson.TransferCounts

theorem vertex_bound {p L e d c : Nat} (hp : 0<p) (hL : 0<L)
    (count : c=p*(3*L+e)+d+1) : p+3*L+e≤2*c := by
  have nonempty : 0<3*L+e := by omega
  have left := Nat.le_mul_of_pos_right p nonempty
  have right := Nat.le_mul_of_pos_left (3*L+e) hp
  omega

theorem reject_palette {p L e d m i j k : Nat} (il : i≤p) (jr : j≤3*L+e) (kd : k≤d)
    (few_left : 3*L+e+d+1<m) (few_right : p*(L+e)+d+1<m)
    (all_seen : L+e<j → k=d) (reject : ∀ a, 2≤a → a≤p → ¬a∣m-1-d) :
    i*j+k+1≠m := by
  intro equality
  have two : 2≤i := by
    apply Nat.le_of_not_lt
    intro small
    have mul := Nat.mul_le_mul (show i≤1 by omega) jr
    rw [Nat.one_mul] at mul
    omega
  have many : L+e<j := by
    apply Nat.lt_of_not_ge
    intro small
    have mul := Nat.mul_le_mul il small
    omega
  have full := all_seen many
  exact reject i two il ⟨j, by omega⟩

#print axioms vertex_bound
#print axioms reject_palette
end Erickson.TransferCounts
