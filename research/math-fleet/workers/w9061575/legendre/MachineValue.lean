import MachineWire

namespace A257926Finite.Legendre.Machine

structure Facts (small : ℕ → ℕ) : Prop where
  wheel_ok : ∀ x, wheel x = phi x (cutoff 0)
  next_ok : ∀ a < 1867, Next (cutoff a) (cutoff (a+1))
  rank_ok : ∀ a < 1868, (cutoff a).primeCounting = a+5
  prefix_ok : ∀ x < 200000, small x = x.primeCounting

def signed (negative : Bool) (v : ℕ) : ZMod modulus :=
  if negative then -(v : ZMod modulus) else v

noncomputable def value : List Request → ZMod modulus
  | [] => 0
  | r::rs => signed r.negative (phi r.x (cutoff r.a)) + value rs

def nextAcc (acc : ℕ) (negative : Bool) (v : ℕ) : ℕ :=
  (acc + (if negative then modulus - v % modulus else v)) % modulus

theorem nextAcc_lt (acc : ℕ) (b : Bool) (v : ℕ) : nextAcc acc b v < modulus :=
  Nat.mod_lt _ positive_modulus

theorem nextAcc_cast (acc : ℕ) (b : Bool) (v : ℕ) :
    (nextAcc acc b v : ZMod modulus) = acc + signed b v := by
  cases b with
  | false =>
    simpa [nextAcc, signed, ZMod.natCast_mod]
  | true =>
    have h := (Nat.mod_lt v positive_modulus).le
    simp [nextAcc, signed, ZMod.natCast_mod, Nat.cast_sub h, ZMod.natCast_self]

theorem leaf_eq (acc : ℕ) (r : Request) (rs : List Request) (v : ℕ) :
    leaf acc (stack rs) r.sign v = pack (nextAcc acc r.negative v) rs := by
  cases r with
  | mk a x b => cases b <;> rfl

/-- The accumulated residue plus the signed pending requests gives the result. -/
def Represents (target : ZMod modulus) (word : ℕ) : Prop :=
  ∃ (acc : ℕ) (rs : List Request),
    acc < modulus ∧ (∀ r ∈ rs, r.Valid) ∧ word = pack acc rs ∧ (acc : ZMod modulus) + value rs = target

theorem discharge {target : ZMod modulus} {acc v : ℕ} {r : Request} {rs : List Request}
    (hs : ∀ j ∈ rs, j.Valid) (hval : v = phi r.x (cutoff r.a))
    (h : (acc : ZMod modulus) + value (r::rs) = target) :
    Represents target (leaf acc (stack rs) r.sign v) := by
  refine ⟨nextAcc acc r.negative v, rs, nextAcc_lt _ _ _, hs, leaf_eq _ _ _ _, ?_⟩
  rw [nextAcc_cast, hval, add_assoc]
  exact h

theorem terminal_count {small : ℕ → ℕ} (fs : Facts small) (r : Request) (hr : r.Valid)
    (hx : 0 < r.x) (hpx : cutoff r.a ≤ r.x) (hcap : r.x < 200000)
    (hsq : r.x ≤ cutoff r.a * cutoff r.a) :
    small r.x + 1 - (r.a + 5) = phi r.x (cutoff r.a) := by
  have hcut : ∀ q : ℕ, q.Prime → cutoff r.a < q → r.x < q^2 := by
    intro q _ hq
    apply lt_of_le_of_lt (show r.x ≤ cutoff r.a ^ 2 by simpa [sq] using hsq)
    exact Nat.pow_lt_pow_left hq (by decide)
  have he := phi_cut hx hpx hcut
  rw [fs.rank_ok _ hr.1] at he
  rw [fs.prefix_ok _ hcap]
  omega

end A257926Finite.Legendre.Machine
