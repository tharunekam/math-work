import CoreMathlib
import Mathlib.Tactic

namespace A154258.Bits.Multiplicity

structure Marks where
  one : Nat
  two : Nat
  three : Nat

def marks (P : Nat) : List Nat → Marks
  | [] => ⟨0,0,0⟩
  | u :: us =>
    let m := marks P us
    let s := P <<< u
    ⟨s ||| m.one, (s &&& m.one) ||| m.two, (s &&& m.two) ||| m.three⟩

def successes (P n : Nat) (us : List Nat) : List Nat :=
  us.filter fun u => (P <<< u).testBit n

theorem marks_spec (P n : Nat) (us : List Nat) :
    ((marks P us).one.testBit n = true ↔ 1 ≤ (successes P n us).length) ∧
    ((marks P us).two.testBit n = true ↔ 2 ≤ (successes P n us).length) ∧
    ((marks P us).three.testBit n = true ↔ 3 ≤ (successes P n us).length) := by
  induction us with
  | nil => simp [marks, successes]
  | cons u us ih =>
    change (((marks P (u :: us)).one.testBit n = true) ↔ _) ∧ _
    rcases ih with ⟨h₁,h₂,h₃⟩
    unfold successes at h₁ h₂ h₃ ⊢
    cases h : (P <<< u).testBit n <;>
      simp [marks, List.filter_cons, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true, h, h₁, h₂, h₃] <;> omega

def PrimeWitness (n p : Nat) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ s t : Nat, 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + (Nat.fib t)^2 = n

theorem witness_of_bounded_residual {P B qs n u : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (cut : B < qs^2) (factors : (List.range qs).all (factorTest P B) = true)
    (labels : rows.all Core.rowTest = true) (within : n-u ≤ B)
    (hu : u ∈ successes P n (rows.map Prod.fst)) : u ≤ n ∧ PrimeWitness n (n-u) := by
  obtain ⟨member,bit⟩ := List.mem_filter.mp hu
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at bit
  obtain ⟨le,marked⟩ := bit
  obtain ⟨⟨v,s,t⟩,hm,eq⟩ := List.mem_map.mp member
  change v = u at eq
  subst v
  have hr := List.all_eq_true.mp labels (u,s,t) hm
  change decide (1<s ∧ 1<t ∧ ((Core.fibPair s).1%2=1 ∨ (Core.fibPair t).1%2=1) ∧
    (Core.fibPair s).1+(Core.fibPair t).1^2=u) = true at hr
  obtain ⟨hs,ht,ho,hv⟩ := of_decide_eq_true hr
  let p := n-u
  change P.testBit p = true at marked
  have hp2 : 2 ≤ p := by
    by_contra! small
    rcases (show p=0 ∨ p=1 by omega) with e|e
    · simp [e,h0] at marked
    · simp [e,h1] at marked
  have pp : p.Prime := (Core.prime_iff_unit_factors p).2
    ⟨hp2, unit_factor_of_mark hp2 cut factors within marked⟩
  have p2 : p ≠ 2 := by intro e; simp [e,h2] at marked
  have odd : Odd p := pp.odd_of_ne_two p2
  refine ⟨le,pp,odd,s,t,hs,ht,?_,?_⟩
  · simpa only [Core.fibPair_eq,Nat.odd_iff] using ho
  · simp only [Core.fibPair_eq] at hv
    omega

theorem witness_of_specific_shift {P B qs n u : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (cut : B < qs^2) (factors : (List.range qs).all (factorTest P B) = true)
    (labels : rows.all Core.rowTest = true) (hn : n ≤ B)
    (hu : u ∈ successes P n (rows.map Prod.fst)) : u ≤ n ∧ PrimeWitness n (n-u) :=
  witness_of_bounded_residual h0 h1 h2 cut factors labels (by omega) hu

private theorem get_three {xs : List Nat} (len : 3 ≤ xs.length) (nd : xs.Nodup) :
    ∃ a b c, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases xs with _ | ⟨a,xs⟩
  · simp at len
  rcases xs with _ | ⟨b,xs⟩
  · simp at len
  rcases xs with _ | ⟨c,xs⟩
  · simp at len
  have ha := (List.nodup_cons.mp nd).1
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  exact ⟨a,b,c,by simp,by simp,by simp,fun e => ha (by simp [e]),
    fun e => ha (by simp [e]),fun e => hb (by simp [e])⟩

theorem three_of_certificate {P B qs n lo : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (cut : B < qs^2) (factors : (List.range qs).all (factorTest P B) = true)
    (labels : rows.all Core.rowTest = true) (nd : (rows.map Prod.fst).Nodup)
    (cover : (((marks P (rows.map Prod.fst)).three ||| (2^lo-1)) &&& (2^(B+1)-1)) =
      2^(B+1)-1) (hl : lo ≤ n) (hn : n ≤ B) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ PrimeWitness n p ∧ PrimeWitness n q ∧ PrimeWitness n r := by
  have h := (marks_spec P n (rows.map Prod.fst)).2.2.mp (interval_bits cover hl hn)
  have nd' : (successes P n (rows.map Prod.fst)).Nodup := nd.filter _
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := get_three h nd'
  obtain ⟨al,pa⟩ := witness_of_specific_shift h0 h1 h2 cut factors labels hn ha
  obtain ⟨bl,pb⟩ := witness_of_specific_shift h0 h1 h2 cut factors labels hn hb
  obtain ⟨cl,pc⟩ := witness_of_specific_shift h0 h1 h2 cut factors labels hn hc
  exact ⟨n-a,n-b,n-c,by omega,by omega,by omega,pa,pb,pc⟩

#print axioms marks_spec
#print axioms witness_of_specific_shift
#print axioms three_of_certificate
end A154258.Bits.Multiplicity
