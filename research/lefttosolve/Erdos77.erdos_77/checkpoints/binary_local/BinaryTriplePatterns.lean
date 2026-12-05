prelude
import BinaryTripleException

namespace Erdos77Binary

private noncomputable def bit (P : Prop) : Int := @ite Int P (Classical.propDecidable P) 1 0

private theorem split_mass (n : Nat) (P : Cube (n+1) → Prop) :
    mass (n+1) P = mass n (fun x => P (false,x)) + mass n (fun x => P (true,x)) := rfl

private theorem empty_mass (n : Nat) : mass n (fun _ => False) = 0 := by
  induction n with
  | zero => exact if_neg (fun h => h)
  | succ n ih => rw [split_mass,ih]; rfl

private theorem point_mass (n : Nat) (a : Cube n) : mass n (fun x => x=a) = 1 := by
  induction n with
  | zero => cases a; exact if_pos rfl
  | succ n ih =>
    rcases a with ⟨p,a⟩
    rw [split_mass]
    have same (t : Bool) : (fun x : Cube n => (t,x)=(t,a)) = (fun x => x=a) := by
      funext x
      exact propext ⟨fun h => congrArg Prod.snd h, fun h => congrArg (fun z => (t,z)) h⟩
    have diff (s t : Bool) (h : s≠t) : (fun x : Cube n => (s,x)=(t,a)) = (fun _ => False) := by
      funext x
      exact propext ⟨fun e => h (congrArg Prod.fst e), False.elim⟩
    cases p
    · erw [same false, diff true false (by decide), ih, empty_mass]
      rfl
    · erw [diff false true (by decide), same true, ih, empty_mass]
      rfl

private theorem sum_add' (n : Nat) (f g : Cube n → Int) :
    total n (fun x => f x+g x) = total n f+total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem mass_le (n : Nat) {P Q : Cube n → Prop} (h : ∀x, P x → Q x) :
    mass n P ≤ mass n Q := by
  apply total_mono
  intro x
  change bit (P x) ≤ bit (Q x)
  by_cases hp : P x
  · simp [bit,hp,h x hp]
  · by_cases hq : Q x <;> simp [bit,hp,hq]

private theorem delete_one (n : Nat) (P : Cube n → Prop) (a : Cube n) :
    mass n P ≤ mass n (fun x => P x ∧ x≠a) + 1 := by
  have pt (x : Cube n) : bit (P x) ≤ bit (P x ∧ x≠a) + bit (x=a) := by
    by_cases h : x=a <;> by_cases p : P x <;> simp [bit,h,p] <;> split <;> decide
  have q := total_mono n pt
  rw [sum_add'] at q
  change mass n P ≤ mass n (fun x => P x ∧ x≠a) + mass n (fun x => x=a) at q
  simpa only [point_mass] using q

/-- Excluding four specified vertices removes at most four members from a binary cube family. -/
theorem mass_puncture_four (n : Nat) (P Q : Cube n → Prop) (a b c d : Cube n)
    (inc : ∀ x, P x → x≠a → x≠b → x≠c → x≠d → Q x) :
    mass n P ≤ mass n Q + 4 := by
  let P1 (x : Cube n) := P x ∧ x≠a
  let P2 (x : Cube n) := P1 x ∧ x≠b
  let P3 (x : Cube n) := P2 x ∧ x≠c
  let P4 (x : Cube n) := P3 x ∧ x≠d
  have h1 : mass n P ≤ mass n P1+1 := delete_one n P a
  have h2 : mass n P1 ≤ mass n P2+1 := delete_one n P1 b
  have h3 : mass n P2 ≤ mass n P3+1 := delete_one n P2 c
  have h4 : mass n P3 ≤ mass n P4+1 := delete_one n P3 d
  have h5 : mass n P4 ≤ mass n Q := by
    apply mass_le
    intro x h
    rcases h with ⟨⟨⟨⟨hx,ha⟩,hb⟩,hc⟩,hd⟩
    exact inc x hx ha hb hc hd
  omega

private theorem measured_pair (n : Nat) (u v : Cube n) (hu : u≠origin n) (hv : v≠origin n)
    (hne : u≠v) (a b : Bool) :
    4*mass n (fun x => dot n u x=a ∧ dot n v x=b) = (2:Int)^n := by
  have pt (x : Cube n) : bit (dot n u x=a ∧ dot n v x=b) = both a b (dot n u x) (dot n v x) := by
    unfold bit both
    by_cases q : dot n u x=a <;> by_cases r : dot n v x=b <;> simp_all [eq_comm]
  change 4*total n (fun x => bit (dot n u x=a ∧ dot n v x=b)) = _
  rw [funext pt, pair_fiber n u v hu hv hne a b]

/-- Removing the origin and three endpoints from a compatible two-mask fiber
costs at most four vertices. -/
theorem additive_triple_lower (n : Nat) (u v w : Cube n)
    (hu : u≠origin n) (hv : v≠origin n) (hw : w≠origin n) (huv : u≠v)
    (line : w=add n u v) (a b : Bool) :
    (2:Int)^n ≤ 4*(mass n (fun x => Edge n a u x ∧ Edge n b v x ∧
      Edge n (a ^^ b) w x)+4) := by
  let P (x : Cube n) := dot n u x=a ∧ dot n v x=b
  let P1 (x : Cube n) := P x ∧ x≠origin n
  let P2 (x : Cube n) := P1 x ∧ x≠u
  let P3 (x : Cube n) := P2 x ∧ x≠v
  let P4 (x : Cube n) := P3 x ∧ x≠w
  have d1 : mass n P ≤ mass n P1+1 := delete_one n P (origin n)
  have d2 : mass n P1 ≤ mass n P2+1 := delete_one n P1 u
  have d3 : mass n P2 ≤ mass n P3+1 := delete_one n P2 v
  have d4 : mass n P3 ≤ mass n P4+1 := delete_one n P3 w
  have inc : ∀ x, P4 x → Edge n a u x ∧ Edge n b v x ∧ Edge n (a ^^ b) w x := by
    intro x H
    rcases H with ⟨⟨⟨⟨⟨ea,eb⟩,x0⟩,xu⟩,xv⟩,xw⟩
    have ew : dot n w x = (a ^^ b) := by rw [line,dot_xor,ea,eb]
    exact ⟨⟨hu,x0,Ne.symm xu,ea⟩,⟨hv,x0,Ne.symm xv,eb⟩,⟨hw,x0,Ne.symm xw,ew⟩⟩
  have lower := mass_le n inc
  have hq : 4*mass n P=(2:Int)^n := measured_pair n u v hu hv huv a b
  omega

/-- From dimension six on, overload occurs precisely on additive triples in
the four parity-compatible color patterns. -/
theorem overload_iff_additive_pattern (n : Nat) (hn : 6 ≤ n) (u v w : Cube n)
    (hu : u≠origin n) (hv : v≠origin n) (hw : w≠origin n)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (a b c : Bool) :
    (2:Int)^n < 8*mass n (fun x => Edge n a u x ∧ Edge n b v x ∧ Edge n c w x) ↔
      w=add n u v ∧ c=(a ^^ b) := by
  have pn := Nat.pow_le_pow_of_le (a := 2) (by decide) hn
  have n64 : (64:Int) ≤ (2:Int)^n := Int.ofNat_le.mpr pn
  constructor
  · intro bad
    have line := overloaded_triple_forces_sum n u v w hu hv hw huv huw hvw a b c bad
    refine ⟨line, ?_⟩
    apply Classical.byContradiction
    intro ne
    have impossible (x : Cube n) (e : Edge n a u x ∧ Edge n b v x ∧ Edge n c w x) : False := by
      have q := e.2.2.2.2.2
      rw [line,dot_xor,e.1.2.2.2,e.2.1.2.2.2] at q
      exact ne q.symm
    have h := mass_le (Q := fun _ => False) n impossible
    rw [empty_mass] at h
    omega
  · rintro ⟨line,rfl⟩
    have h := additive_triple_lower n u v w hu hv hw huv line a b
    omega

/-- Deleting a member subtracts exactly one from the size of the family. -/
theorem mass_delete_member (n : Nat) (P : Cube n → Prop) (a : Cube n) (ha : P a) :
    mass n P = mass n (fun x => P x ∧ x≠a)+1 := by
  have pt (x : Cube n) : bit (P x) = bit (P x ∧ x≠a)+bit (x=a) := by
    by_cases hx : x=a
    · subst x; simp [bit,ha]
    · by_cases hp : P x <;> simp [bit,hx,hp]
  have h := congrArg (total n) (funext pt)
  rw [sum_add'] at h
  change mass n P = mass n (fun x => P x ∧ x≠a)+mass n (fun x => x=a) at h
  simpa only [point_mass] using h

end Erdos77Binary

#print axioms Erdos77Binary.additive_triple_lower
#print axioms Erdos77Binary.overload_iff_additive_pattern
#print axioms Erdos77Binary.mass_puncture_four
#print axioms Erdos77Binary.mass_delete_member
