import Mathlib

/-! A uniform obstruction for every divisor of (p+19)/20 in the canonical
Sierpiński exceptional progression. The seven classes of p are the exact
survivors of the modulus-19 mask 7558. -/

namespace Sierpinski.OffsetNineteen

def possible (p d : ℕ) : Bool :=
  match p with
  | 1 => [1,2,4,5,7,8,10,11,12].contains d
  | 2 => [1,2,4,5,8,10].contains d
  | 7 => [1,7,11].contains d
  | 8 => [1,2,4,8].contains d
  | 10 => [1,2,4,5,10,12].contains d
  | 11 => [1,7,11].contains d
  | 12 => [1,5,10,12].contains d
  | _ => false

def entry {R : Type*} [CommSemiring R] (d e : R) (i : Fin 12) : R :=
  match i.val with
  | 0 => 1 | 1 => 2 | 2 => 4
  | 3 => d | 4 => 2*d | 5 => 4*d
  | 6 => e | 7 => 2*e | 8 => 4*e
  | 9 => d*e | 10 => 2*(d*e) | _ => 4*(d*e)

def complementary (i : Fin 12) : Fin 12 := ⟨11-i.val,by omega⟩

theorem entry_dvd (d e : ℕ) (i : Fin 12) : entry d e i ∣ 4*(d*e) := by
  refine ⟨entry d e (complementary i),?_⟩
  fin_cases i <;> norm_num [entry,complementary] <;> ring

theorem cast_entry (d e : ℕ) (i : Fin 12) :
    ((entry (R := ℕ) d e i : ℕ) : ZMod 19) = entry (d : ZMod 19) (e : ZMod 19) i := by
  fin_cases i <;> simp [entry]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem checked_rows : ∀ p d e : ZMod 19, d*e=p →
    p.val ∈ ([1,2,7,8,10,11,12] : List ℕ) → possible p.val d.val = false →
    ∃ i j : Fin 12, entry d e i + entry d e j = 0 ∨
      entry d e i + p*entry d e j = 0 := by decide +kernel

/-- A failing table entry produces the original bounded, weighted divisor witness. -/
theorem registered_witness {p n d : ℕ} (heq : p+19=20*n) (hcap : 19 ≤ 2*p)
    (hp : p%19 ∈ ([1,2,7,8,10,11,12] : List ℕ)) (hdiv : d ∣ n)
    (hex : possible (p%19) (d%19) = false) :
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ, a ∣ x ∧ b ∣ x ∧
      ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b) := by
  obtain ⟨e,rfl⟩ := hdiv
  have hmod : (d : ZMod 19)*(e : ZMod 19) = (p : ZMod 19) := by
    have hz := congrArg (fun z : ℕ => (z : ZMod 19)) heq
    push_cast at hz
    have h19 : (19 : ZMod 19)=0 := by decide
    have h20 : (20 : ZMod 19)=1 := by decide
    simpa only [h19,h20,add_zero,one_mul] using hz.symm
  have hp' : (p : ZMod 19).val ∈ ([1,2,7,8,10,11,12] : List ℕ) := by
    simpa only [ZMod.val_natCast] using hp
  have hex' : possible (p : ZMod 19).val (d : ZMod 19).val = false := by
    simpa only [ZMod.val_natCast] using hex
  obtain ⟨i,j,hij⟩ := checked_rows _ _ _ hmod hp' hex'
  have hoff : 5*(4*(d*e))-p=19 := by omega
  refine ⟨4*(d*e),by omega,by omega,entry d e i,entry d e j,entry_dvd d e i,entry_dvd d e j,?_⟩
  rw [hoff]
  rcases hij with h | h
  · left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add,cast_entry] using h
  · right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add,Nat.cast_mul,cast_entry] using h

/-- Every hypothetical exception has all its divisors in its exact row. -/
theorem residual {p : ℕ} (hclass : p % 278460 = 1) (hp : 10 ≤ p)
    (hmask : (7558 : ℕ).testBit (p % 19) = true)
    (remaining : (∀ d : ℕ, d ∣ (p+19)/20 → possible (p%19) (d%19) = true) →
      ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ, a ∣ x ∧ b ∣ x ∧
        ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)) :
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ, a ∣ x ∧ b ∣ x ∧
      ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b) := by
  by_cases h : ∀ d : ℕ, d ∣ (p+19)/20 → possible (p%19) (d%19) = true
  · exact remaining h
  push_neg at h
  obtain ⟨d,hd,hbad⟩ := h
  have hlow : p%20=1 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 20 ∣ 278460),hclass]
  have eq : p+19=20*((p+19)/20) := by omega
  have mask_rows : ∀ i : Fin 19, (7558 : ℕ).testBit i.val = true →
      i.val ∈ ([1,2,7,8,10,11,12] : List ℕ) := by decide +kernel
  have row := mask_rows ⟨p%19,Nat.mod_lt _ (by decide)⟩ hmask
  have hb : possible (p%19) (d%19) = false := by simpa using hbad
  exact registered_witness eq (by omega) row hd hb

/-- Six sectors encode the positive and negative discrete logs in the four
non-subgroup rows. Caps are 3,3,3,2,2,3, respectively. -/
def rowNumber (k : Fin 6) : ℕ :=
  match k.val with | 0 => 8 | 1 => 12 | 2 => 2 | 3 => 2 | _ => 10

def forward (k : Fin 6) : Bool := [0,2,4].contains k.val

def cap (k : Fin 6) : ℕ := if [3,4].contains k.val then 2 else 3

def rank (k : Fin 6) (a : ℕ) : ℕ :=
  if forward k then
    match a with | 2 => 1 | 4 => 2 | 8 => 3 | _ => 0
  else match a with | 10 => 1 | 5 => 2 | 12 => 3 | _ => 0

def inside (k : Fin 6) (a : ℕ) : Prop :=
  a=1 ∨ (0<rank k a ∧ rank k a≤cap k)

instance (k : Fin 6) (a : ℕ) : Decidable (inside k a) := by
  unfold inside
  infer_instance

set_option maxHeartbeats 1500000 in
private theorem rank_step : ∀ k : Fin 6, ∀ a b : Fin 19, inside k a.val →
    0 < rank k b.val → rank k b.val ≤ cap k →
    possible (rowNumber k) ((b.val*a.val)%19) = true →
    inside k ((b.val*a.val)%19) ∧ rank k a.val+1 ≤ rank k ((b.val*a.val)%19) := by
  decide +kernel

private theorem rank_one (k : Fin 6) : rank k 1=0 := by
  fin_cases k <;> decide

/-- An arbitrary factor list in the selected sector has bounded length.
The factors need not be prime; their product need only divide n. -/
theorem factor_list_bound (k : Fin 6) {n : ℕ}
    (hall : ∀ d : ℕ, d ∣ n → possible (rowNumber k) (d%19) = true)
    (L : List ℕ) (hprod : L.prod ∣ n)
    (hf : ∀ a ∈ L, 0 < rank k (a%19) ∧ rank k (a%19) ≤ cap k) :
    L.length ≤ cap k := by
  have aux : ∀ T : List ℕ, T.prod ∣ n →
      (∀ a ∈ T, 0 < rank k (a%19) ∧ rank k (a%19) ≤ cap k) →
      inside k (T.prod%19) ∧ T.length ≤ rank k (T.prod%19) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      exact ⟨Or.inl (by decide),Nat.zero_le _⟩
    | cons q T ih =>
      intro ht hq
      have hd : T.prod ∣ q*T.prod := ⟨q,Nat.mul_comm _ _⟩
      obtain ⟨hint,hlen⟩ := ih (hd.trans ht) (fun a ha => hq a (List.mem_cons_of_mem _ ha))
      obtain ⟨hl,hu⟩ := hq q (List.mem_cons_self ..)
      have hnext := rank_step k ⟨T.prod%19,Nat.mod_lt _ (by decide)⟩
        ⟨q%19,Nat.mod_lt _ (by decide)⟩ hint hl hu
      change inside k ((q*T.prod)%19) ∧ T.length+1 ≤ rank k ((q*T.prod)%19)
      have valid := hall (q*T.prod) ht
      rw [Nat.mul_mod] at valid ⊢
      obtain ⟨hi,hg⟩ := hnext valid
      exact ⟨hi,by omega⟩
  obtain ⟨hs,hlen⟩ := aux L hprod hf
  rcases hs with he | ⟨_,hc⟩
  · rw [he,rank_one] at hlen
    omega
  · exact hlen.trans hc

end Sierpinski.OffsetNineteen
