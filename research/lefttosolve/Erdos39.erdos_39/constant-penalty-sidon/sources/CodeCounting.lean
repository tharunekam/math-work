prelude
import PrimeCodeSidon

namespace DenseSidon.MixedRadix

private theorem label_bound {p X : Nat} (h : p^21 ≤ 2^(8*X)) : p ≤ 2^X := by
  by_cases bad : 2^X < p
  · have q := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left bad (by decide : 21≠0)) h
    rw [← Nat.pow_mul] at q
    have reverse := Nat.pow_le_pow_right (by decide : 0<2) (show 8*X ≤ X*21 by omega)
    exact False.elim ((Nat.not_lt_of_ge reverse) q)
  · omega

/-- Distinct prime labels in the code have distinct numerical words. -/
theorem Code.word_injective (C : Code) (p r : Nat) (hp : C.allowed p) (hr : C.allowed r)
    (same : C.word p=C.word r) : p=r := by
  let N := max (C.height p) (C.height r)
  have pn : C.height p≤N := Nat.le_max_left _ _
  have rn : C.height r≤N := Nat.le_max_right _ _
  have padp := stable_padding (fun j => 4*C.q j) (C.digit p) _ N pn (C.active p hp).2
  have padr := stable_padding (fun j => 4*C.q j) (C.digit r) _ N rn (C.active r hr).2
  have eql : encode (fun j => 4*C.q j) (C.digit p) N = encode (fun j => 4*C.q j) (C.digit r) N :=
    Eq.trans padp (Eq.trans same padr.symm)
  have pos (j : Nat) : 0<C.q j := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) (C.grows j)
  have dbl := equal_sum_lengths _ _ _ _ _ N _ _ _ _ pos (Nat.le_refl _) (Nat.le_refl _) pn rn
    (C.active p hp) (C.active p hp) (C.active r hr) (C.active r hr) (by rw [eql])
  have height := dbl.1
  have below (x : Nat) (hx : C.allowed x) (j : Nat) : C.digit x j < 4*C.q j := by
    have := (occupancy (C.active x hx) (C.active x hx) (pos j)).2.2
    omega
  have digits := digits_unique _ _ _ N (fun j _ => below p hp j) (fun j _ => below r hr j) eql
  let s := C.height p
  have mods : ∀ m, m∈moduli C.q 0 s → p%m = r%m := by
    intro m hm
    obtain ⟨j,_,hi,rfl⟩ := index_of_member _ _ _ hm
    have jsmall : j<C.height p := by change j<0+C.height p at hi; omega
    rw [C.reads p hp j jsmall,C.reads r hr j (by omega),digits j (by omega)]
  by_cases e : p=r
  · exact e
  have gap := residue_product_bound _ (coprime_moduli _ C.coprime _ _) mods e
  have large : 2^(s*s)<(moduli C.q 0 s).prod := by
    simpa using (modulus_growth C.q C.grows 0 s).2 (C.positive_height p hp)
  have smallp : p≤2^(s*s) := label_bound (C.size p hp)
  have smallr := label_bound (C.size r hr)
  rw [←height] at smallr
  exact False.elim ((Nat.not_lt_of_ge (Nat.max_le.mpr ⟨smallp,smallr⟩)) (Nat.lt_of_lt_of_le large gap))

/-- Binary size bound for every carry-free digit vector started at coordinate s. -/
theorem encode_capacity (q d : Nat → Nat) (bounded : ∀ j, q j ≤ 2^(2*j+2))
    (digits : ∀ j, d j < 4*q j) (s n : Nat) :
    encode (fun i => 4*q (s+i)) (fun i => d (s+i)) n < 2^(2*s*n+n*n+3*n) := by
  induction n generalizing s with
  | zero => simp [encode]
  | succ n ih =>
    have tail := ih (s+1)
    have label := digits s
    have carry := Nat.mul_le_mul_left (4*q s) (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ] at carry
    have radix : 4*q s ≤ 2^(2*s+4) := by
      have r := Nat.mul_le_mul_left 4 (bounded s)
      have e : 2*s+4=2+(2*s+2) := by omega
      rw [e,Nat.pow_add]
      exact r
    have upper := Nat.mul_le_mul_right (2^(2*(s+1)*n+n*n+3*n)) radix
    have e : 2*s*(n+1)+(n+1)*(n+1)+3*(n+1) =
        (2*s+4)+(2*(s+1)*n+n*n+3*n) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    rw [e,Nat.pow_add]
    simp only [encode,Nat.add_zero]
    have ep : (fun i => 4*q (s+(i+1))) = (fun i => 4*q ((s+1)+i)) := by
      funext i; rw [show s+(i+1)=(s+1)+i by omega]
    have ed : (fun i => d (s+(i+1))) = (fun i => d ((s+1)+i)) := by
      funext i; rw [show s+(i+1)=(s+1)+i by omega]
    rw [ep,ed]
    omega

/-- A k-digit word has value below 2^(k²+3k) for the Bertrand choice of the moduli. -/
theorem Code.word_size (C : Code) (upper : ∀ j, C.q j ≤ 2^(2*j+2)) (p : Nat) (hp : C.allowed p) :
    C.word p < 2^(C.height p*C.height p+3*C.height p) := by
  have small (j : Nat) : C.digit p j < 4*C.q j := by
    have pos := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) (C.grows j)
    have := (occupancy (C.active p hp) (C.active p hp) pos).2.2
    omega
  simpa [Code.word] using encode_capacity C.q (C.digit p) upper small 0 (C.height p)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.Code.word_injective
#print axioms DenseSidon.MixedRadix.Code.word_size

#print axioms DenseSidon.MixedRadix.encode_capacity
