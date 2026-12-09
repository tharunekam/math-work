module
prelude
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega
public import Init.Tactics
public import Init.RCases
public import Init.ByCases

@[expose] public section
namespace CofactorCRT

private theorem inverse (z m n : Nat) (bound : m+n ≤ z) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    ∃ u v : Nat, m*u = n*v+1 := by
  induction z generalizing m n with
  | zero => omega
  | succ z ih =>
    by_cases h : m < n
    · have he : n = (n-m) + m*1 := by omega
      have hcop : m.Coprime (n-m) := by
        change m.gcd (n-m) = 1
        change m.gcd n = 1 at hc
        conv at hc => lhs; arg 2; rw [he]
        rw [Nat.gcd_comm] at hc ⊢
        simpa only [Nat.gcd_add_mul_left_left] using hc
      obtain ⟨u,v,e⟩ := ih m (n-m) (by omega) hm (by omega) hcop
      refine ⟨u+v,v,?_⟩
      have step := congrArg (fun t => t*v) he
      simp only [Nat.add_mul, Nat.mul_one] at step
      rw [Nat.mul_add]
      omega
    · by_cases h' : n < m
      · have he : m = (m-n) + n*1 := by omega
        have hcop : (m-n).Coprime n := by
          change (m-n).gcd n = 1
          change m.gcd n = 1 at hc
          conv at hc => lhs; arg 1; rw [he]
          simpa only [Nat.gcd_add_mul_left_left] using hc
        obtain ⟨u,v,e⟩ := ih (m-n) n (by omega) (by omega) hn hcop
        refine ⟨u,v+u,?_⟩
        have step := congrArg (fun t => t*u) he
        simp only [Nat.add_mul, Nat.mul_one] at step
        rw [Nat.mul_add]
        omega
      · have eq : m=n := by omega
        subst n
        have one : m=1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hc
        exact ⟨1,0,by simp [one]⟩

/-- A simultaneous pair of arbitrary residues for coprime positive moduli. -/
theorem solve (m n a b : Nat) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    ∃ x : Nat, x % m = a % m ∧ x % n = b % n := by
  obtain ⟨u,v,huv⟩ := inverse (m+n) m n (Nat.le_refl _) hm hn hc
  let w := (n-1)*a + b
  refine ⟨a + m*(u*w), Nat.add_mul_mod_self_left .., ?_⟩
  have step := congrArg (fun t => t*w) huv
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at step
  have na : n*a = (n-1)*a + a := by
    conv => lhs; arg 1; rw [show n = (n-1)+1 by omega]
    rw [Nat.add_mul,Nat.one_mul]
  have exactEq : a+m*(u*w) = b+n*(v*w+a) := by
    rw [show n*(v*w+a) = n*(v*w)+n*a from Nat.mul_add ..]
    have wEq : w = (n-1)*a+b := rfl
    omega
  rw [exactEq, Nat.add_mul_mod_self_left]
end CofactorCRT
