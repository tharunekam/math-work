import Init

/-! An exact finite residue sieve for the ten forced prime forms in a free
repeated supplier component. All arithmetic is checked by the Lean kernel. -/
namespace SupplierResidue1260

def forms : List (Nat × Nat) :=
  [(2,1),(4,3),(8,1),(16,3),(32,7),(64,15),(128,31),(256,63),
   (512,127),(1024,255)]

def moduli : List Nat := [7,17,29,37,113]

def pass (x m : Nat) : Bool :=
  forms.all (fun ab => decide ((ab.1*x)%m ≠ ab.2%m))

def keep (r : Nat) : Bool :=
  (r%30 == 29) && decide ((2*r+1)%7 ≠ 0) && decide ((2*r+3)%7 ≠ 0) &&
  moduli.all (fun m => pass (4^r%m) m)

/-- The only allowed residue in a complete period. -/
theorem finite_sieve : (List.range 1260).filter keep = [1259] := by
  decide +kernel

private theorem mod_period (r k m : Nat) (step : 4^1260%m = 1) :
    4^(r+1260*k)%m = 4^r%m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r+1260*(k+1) = (r+1260*k)+1260 by omega, Nat.pow_add,
      Nat.mul_mod, ih, step, Nat.mul_one, Nat.mod_mod]

private theorem modulus_period {m : Nat} (hm : m ∈ moduli) : 4^1260%m=1 := by
  simp only [moduli, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- A surviving integer is minus one modulo 1260 whenever its two exponents
avoid seven and none of the ten required prime forms has a listed divisor. -/
theorem residue {s : Nat} (initial : s%30=29)
    (exp₁ : (2*s+1)%7 ≠ 0) (exp₂ : (2*s+3)%7 ≠ 0)
    (avoid : ∀ m ∈ moduli, ∀ f ∈ forms, (f.1*(4^s%m))%m ≠ f.2%m) :
    s%1260=1259 := by
  let r := s%1260
  have decomposed : r+1260*(s/1260)=s := Nat.mod_add_div s 1260
  have hr : r<1260 := Nat.mod_lt _ (by decide)
  have initialR : r%30=29 := by omega
  have expR₁ : (2*r+1)%7 ≠ 0 := by omega
  have expR₂ : (2*r+3)%7 ≠ 0 := by omega
  have passes : moduli.all (fun m => pass (4^r%m) m) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    have stage : 4^1260%m = 1 := modulus_period (m := m) hm
    have same := mod_period r (s/1260) m stage
    rw [decomposed] at same
    unfold pass
    apply List.all_eq_true.mpr
    intro f hf
    exact decide_eq_true (by rw [← same]; exact avoid m hm f hf)
  have kept : keep r = true := by simp [keep,initialR,expR₁,expR₂,passes]
  have membership : r ∈ (List.range 1260).filter keep :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hr,kept⟩
  rw [finite_sieve] at membership
  simpa using membership

end SupplierResidue1260

#print axioms SupplierResidue1260.finite_sieve
#print axioms SupplierResidue1260.residue
