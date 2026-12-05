module
public import MultiStandard
public import Init.Data.List.Perm

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier

abbrev f (s : Nat) := (Core.fibPair s).1

def rough (D p : Nat) : Bool :=
  (List.range D).all fun d => decide (d ≤ 1 ∨ d = p ∨ p % d ≠ 0)

def allows (n D s t : Nat) (xs : List Nat) : Bool :=
  let p := n - (f s + f t ^ 2)
  if 1<s ∧ 1<t ∧ (f s % 2 = 1 ∨ f t % 2 = 1) ∧ p % 2 = 1 ∧ rough D p = true then
    decide (p ∈ xs)
  else true

def checkBox (n S T D : Nat) (xs : List Nat) : Bool :=
  (List.range S).all fun s => (List.range T).all fun t => allows n D s t xs

theorem rough_of_prime (D : Nat) {p : Nat} (hp : p.Prime) : rough D p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_cases h : p % d = 0
  · rcases (Nat.prime_def.mp hp).2 d (Nat.dvd_of_mod_eq_zero h) with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h)

theorem mem_of_box {n S T D p : Nat} {xs : List Nat}
    (hS : n < f S) (hT : n < f T ^ 2) (hbox : checkBox n S T D xs = true)
    (w : ActualWitness p n) : p ∈ xs := by
  obtain ⟨hp,ho,s,t,hs,ht,par,eq⟩ := w
  have ff (i : Nat) : f i = Nat.fib i := by simp only [f,Core.fibPair_eq]
  have hsum : p + (f s + f t ^ 2) = n := by simpa only [ff,Nat.add_assoc] using eq
  have sl : s < S := by
    apply Nat.lt_of_not_ge
    intro ge
    have hle := Nat.fib_mono ge
    rw [ff] at hS
    omega
  have tl : t < T := by
    apply Nat.lt_of_not_ge
    intro ge
    have hle := Nat.pow_le_pow_left (Nat.fib_mono ge) 2
    rw [ff] at hT
    omega
  have v : n - (f s + f t ^ 2) = p := by omega
  have oddPair : f s % 2 = 1 ∨ f t % 2 = 1 := by
    simpa only [ff,Nat.odd_iff] using par
  have row := List.all_eq_true.mp hbox s (List.mem_range.mpr sl)
  have cell := List.all_eq_true.mp row t (List.mem_range.mpr tl)
  have condition : 1<s ∧ 1<t ∧ (f s % 2 = 1 ∨ f t % 2 = 1) ∧ p % 2 = 1 ∧ rough D p = true :=
    ⟨hs,ht,oddPair,Nat.odd_iff.mp ho,rough_of_prime D hp⟩
  simpa only [allows,v,if_pos condition,decide_eq_true_eq] using cell

def HasWitnesses (k n : Nat) : Prop :=
  ∃ ps : List Nat, ps.Nodup ∧ ps.length = k ∧ ∀ p ∈ ps, ActualWitness p n

theorem fails_of_box {n S T D k : Nat} (xs : List Nat)
    (hS : n < f S) (hT : n < f T ^ 2) (hbox : checkBox n S T D xs = true)
    (tooFew : xs.length < k) : ¬ HasWitnesses k n := by
  intro ⟨ps,hd,hl,hw⟩
  have sub : ps ⊆ xs := fun p hp => mem_of_box hS hT hbox (hw p hp)
  have hle := hd.length_le_of_subset sub
  omega

theorem frontier_iff {B k cut lower : Nat}
    (hc : 0 < cut) (hb : cut ≤ B)
    (good : ∀ n, cut ≤ n → n ≤ B → HasWitnesses k n)
    (bad : ¬ HasWitnesses k (cut-1)) :
    (∀ n, lower ≤ n → n ≤ B → HasWitnesses k n) ↔ cut ≤ lower := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro small
    exact bad (h (cut-1) (by omega) (by omega))
  · intro h n hn hb'
    exact good n (Nat.le_trans h hn) hb'

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.fails_of_box
