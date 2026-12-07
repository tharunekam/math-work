import Init

namespace Prefix991.PeriodicScreen

theorem periodic_power (b q d n : Nat) (hq : 1 < q) (cycle : b^d % q = 1) :
    b^n % q = b^(n%d) % q := by
  calc
    b^n % q = b^(n%d + d*(n/d)) % q := by rw [Nat.mod_add_div]
    _ = (b^(n%d) * (b^d)^(n/d)) % q := by rw [Nat.pow_add, Nat.pow_mul]
    _ = b^(n%d) % q := by
      rw [Nat.mul_mod, Nat.pow_mod (b^d) (n/d) q, cycle, Nat.one_pow,
        Nat.mod_eq_of_lt hq, Nat.mul_one, Nat.mod_mod]

theorem composite_witness {b q d r : Nat} (hq : 1 < q) (hd : 0 < d) (divides : q ∣ r)
    (cycle : b^d % q = 1) (order : ∀ i : Fin d, b^i.val % q = 1 → i.val = 0)
    (nonzero : (r-1)%d ≠ 0) : b^(r-1) % r ≠ 1 := by
  intro passed
  have hx := congrArg (fun x : Nat => x % q) passed
  change b^(r-1) % r % q = 1 % q at hx
  rw [Nat.mod_mod_of_dvd _ divides, Nat.mod_eq_of_lt hq, periodic_power b q d (r-1) hq cycle] at hx
  exact nonzero (order ⟨(r-1)%d, Nat.mod_lt _ hd⟩ hx)


private structure Entry where
  q : Nat
  b : Nat
  d : Nat
  qGt : 1 < q
  dPos : 0 < d
  base : b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7
  cycle : b^d % q = 1
  order : ∀ i : Fin d, b^i.val % q = 1 → i.val = 0

private def bad (r : Nat) (w : Entry) : Bool :=
  (r % w.q == 0) && ((r-1) % w.d != 0)

private theorem bad_rejects {r : Nat} (w : Entry) (h : bad r w = true) :
    ¬ (∀ b : Nat, (b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7) → b^(r-1) % r = 1) := by
  intro allBases
  simp only [bad, Bool.and_eq_true] at h
  obtain ⟨divides, nonzero⟩ := h
  apply composite_witness w.qGt w.dPos (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divides))
    w.cycle w.order _ (allBases w.b w.base)
  intro z
  simp [z] at nonzero

private def e11 : Entry := ⟨11,2,10,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e13 : Entry := ⟨13,2,12,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e17 : Entry := ⟨17,3,16,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e19 : Entry := ⟨19,2,18,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e23 : Entry := ⟨23,5,22,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e29 : Entry := ⟨29,2,28,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e31 : Entry := ⟨31,3,30,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e37 : Entry := ⟨37,2,36,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e41 : Entry := ⟨41,7,40,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e43 : Entry := ⟨43,3,42,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e47 : Entry := ⟨47,5,46,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e53 : Entry := ⟨53,2,52,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e59 : Entry := ⟨59,2,58,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e61 : Entry := ⟨61,2,60,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e67 : Entry := ⟨67,2,66,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e71 : Entry := ⟨71,7,70,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e73 : Entry := ⟨73,5,72,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e79 : Entry := ⟨79,3,78,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e83 : Entry := ⟨83,2,82,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e89 : Entry := ⟨89,3,88,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e97 : Entry := ⟨97,5,96,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e101 : Entry := ⟨101,2,100,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e103 : Entry := ⟨103,5,102,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e107 : Entry := ⟨107,2,106,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e109 : Entry := ⟨109,2,36,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e113 : Entry := ⟨113,3,112,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e127 : Entry := ⟨127,3,126,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e131 : Entry := ⟨131,2,130,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def entries : List Entry := [e11,e13,e17,e19,e23,e29,e31,e37,e41,e43,e47,e53,e59,e61,e67,e71,e73,e79,e83,e89,e97,e101,e103,e107,e109,e113,e127,e131]

def sieve (r : Nat) : Bool := decide (7 < r) && (Nat.gcd 2504268947869655908435103795582913870955290321203 r != 1) && entries.any (bad r)

theorem sieve_rejects (r : Nat) (h : sieve r = true) :
    (7 < r) ∧ ¬ (∀ b : Nat, (b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7) → b^(r-1) % r = 1) := by
  simp only [sieve, Bool.and_eq_true] at h
  obtain ⟨⟨hr, _⟩, hlist⟩ := h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hlist
  exact ⟨of_decide_eq_true hr, bad_rejects w hw⟩

end Prefix991.PeriodicScreen
#print axioms Prefix991.PeriodicScreen.sieve_rejects
