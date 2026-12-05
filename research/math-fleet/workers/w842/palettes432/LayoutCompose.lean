import Compose

namespace EricksonFamily

theorem combine_layout {model : Nat → Nat → Prop} (empty : model 0 0) (single : model 1 0)
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    {s t u L M N : Nat} (p : Supports model s L) (q : Supports model t M) (r : Supports model u N)
    {n k a b e : Nat} (cap : s*a+t*b+u*e≤n) (eq : k+L*a+M*b+N*e=triangle n) : model n k := by
  have left := supports_repeat empty join p a
  have middle := supports_repeat empty join q b
  have right := supports_repeat empty join r e
  have rest := supports_repeat empty join (show Supports model 1 0 from ⟨0,single,rfl⟩)
      (n-(s*a+t*b+u*e))
  simp only [Nat.one_mul,Nat.zero_mul] at rest
  have result := supports_join join (supports_join join (supports_join join left middle) right) rest
  rw [Nat.add_sub_of_le cap,Nat.add_zero] at result
  obtain ⟨k',hk',heq⟩ := result
  have same : k'=k := by omega
  simpa only [same] using hk'

theorem budget_of_loss {n k c loss : Nat} (positive : 0<k) (total : k≤c) (four : 4≤c)
    (cost : loss≤3*n) (count : k+loss=triangle n) : 0<n ∧ n≤2*c := by
  constructor
  · by_cases zero : n=0
    · subst n; simp [triangle] at count; omega
    · omega
  · by_cases big : 9≤n
    · have bound := Nat.mul_le_mul_left n (show 8≤n-1 by omega)
      rw [Nat.mul_comm n 8] at bound
      unfold triangle at count
      omega
    · omega

end EricksonFamily
