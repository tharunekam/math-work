import Repeated41TailRows

namespace Repeated41TailPratt
open Repeated41TailRows

/-- Binary modular exponentiation. Fuel is only a structural termination bound. -/
def powLoop (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1%m
  | fuel+1, e => if e=0 then 1%m else
      let r := powLoop m a fuel (e/2)
      (r*r*a^(e%2))%m

theorem powLoop_correct (m a fuel e : Nat) (he : e<2^fuel) : powLoop m a fuel e = a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have hz : e=0 := by simpa using he
    simp [powLoop,hz]
  | succ f ih =>
    by_cases hz : e=0
    · simp [powLoop,hz]
    · have hh : e/2 < 2^f := by rw [Nat.pow_succ] at he; omega
      rw [powLoop,if_neg hz,ih _ hh]
      have tw : (a^(e/2)%m*(a^(e/2)%m))%m=(a^(e/2)*a^(e/2))%m := by
        rw [Nat.mod_mul_mod,Nat.mul_mod_mod]
      rw [← Nat.mod_mul_mod _ (a^(e%2)) m,tw,Nat.mod_mul_mod,←Nat.pow_add,←Nat.pow_add]
      rw [show e/2+e/2+e%2=e by omega]

def powMod (m a e : Nat) : Nat := powLoop m a e e

theorem powMod_correct (m a e : Nat) : powMod m a e = a^e%m :=
  powLoop_correct m a e e Nat.lt_two_pow_self

structure Node where
  number : Nat
  witness : Nat
  factors : List (Nat × Nat)

def factorProduct (fs : List (Nat × Nat)) : Nat := (fs.map (fun f => f.1^f.2)).prod

/-- Arithmetic form of the Lucas primality theorem. -/
def Lucas : Prop := ∀ p a fs, 2≤p → factorProduct fs=p-1 →
  a^(p-1)%p=1 → (∀ f∈fs, PrimeDivisors f.1 ∧ a^((p-1)/f.1)%p≠1) → PrimeDivisors p

def listed (p : Nat) : List Nat → Bool
  | [] => false
  | q::qs => decide (p=q) || listed p qs

private theorem listed_sound {p : Nat} {xs : List Nat} (h : listed p xs=true) : p∈xs := by
  induction xs with
  | nil => simp [listed] at h
  | cons q qs ih =>
    simp only [listed, Bool.or_eq_true, decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp_right ih)

def primeB (known : List Nat) (p : Nat) : Bool := listed p known || trialPrime p

def Checked (known : List Nat) : Prop := ∀ p ∈ known, PrimeDivisors p

private theorem fromPrimeB {known : List Nat} (h : Checked known) {p : Nat}
    (hp : primeB known p=true) : PrimeDivisors p := by
  simp only [primeB,Bool.or_eq_true] at hp
  exact hp.elim (fun hh => h p (listed_sound hh)) trialPrime_sound

def nodeB (known : List Nat) (n : Node) : Bool :=
  decide (2≤n.number ∧ factorProduct n.factors=n.number-1 ∧ powMod n.number n.witness (n.number-1)=1) &&
  n.factors.all (fun f => primeB known f.1 && decide (powMod n.number n.witness ((n.number-1)/f.1)≠1))

private theorem node_sound (lucas : Lucas) (n : Node) {known : List Nat} (hk : Checked known)
    (h : nodeB known n=true) : PrimeDivisors n.number := by
  simp only [nodeB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,powMod_correct] at h
  exact lucas _ _ _ h.1.1 h.1.2.1 h.1.2.2 (fun f hf => ⟨fromPrimeB hk (h.2 f hf).1,(h.2 f hf).2⟩)

def nodesB (known : List Nat) : List Node → Bool
  | [] => true
  | n::ns => nodeB known n && nodesB (n.number::known) ns

theorem nodes_sound (lucas : Lucas) {known : List Nat} (hk : Checked known) {ns : List Node}
    (h : nodesB known ns=true) : Checked (ns.map Node.number ++ known) := by
  induction ns generalizing known with
  | nil => exact hk
  | cons n ns ih =>
    simp only [nodesB, Bool.and_eq_true] at h
    obtain ⟨hn,hr⟩ := h
    have hn' := node_sound lucas n hk hn
    have h' : Checked (n.number::known) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hm
      · exact hn'
      · exact hk p hm
    have tail := ih h' hr
    intro p hp
    simp only [List.map_cons,List.cons_append,List.mem_cons,List.mem_append] at hp
    rcases hp with rfl|hm|hm
    · exact hn'
    · exact tail p (List.mem_append.mpr (Or.inl hm))
    · exact hk p hm

theorem trial_complete {p : Nat} (hp : PrimeDivisors p) : trialPrime p=true := by
  have hpos := hp.1
  have sq : p.sqrt<p := by
    by_cases h : p≤p.sqrt
    · have h1 := Nat.mul_le_mul h h
      have h2 := Nat.mul_le_mul_right p hp.1
      have h3 := Nat.sqrt_le p
      omega
    · omega
  simp only [trialPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  refine ⟨⟨hp.1,Nat.lt_succ_sqrt p⟩,?_⟩
  intro t ht
  by_cases h2 : t<2
  · exact Or.inl h2
  · refine Or.inr (fun hm => ?_)
    rcases hp.2 t (Nat.dvd_of_mod_eq_zero hm) with hh|hh <;> omega

def validB (known : List Nat) (p : Nat) : Bool := primeB known p && decide (p∉anchors)

private theorem valid_transfer {known : List Nat} (hk : Checked known) {p : Nat}
    (h : validB known p=true) : admissibleB p=true := by
  simp only [validB, Bool.and_eq_true] at h
  simp only [admissibleB, Bool.and_eq_true]
  exact ⟨trial_complete (fromPrimeB hk h.1),h.2⟩

def chainB' (known : List Nat) (q : Nat) : List Nat → Bool
  | [] => decide (q≤18128)
  | p::ps => validB known p && decide ((q+1)%p=0) && chainB' known p ps

private theorem chain_transfer {known : List Nat} (hk : Checked known) {q : Nat} {xs : List Nat}
    (h : chainB' known q xs=true) : chainB q xs=true := by
  induction xs generalizing q with
  | nil => exact h
  | cons p ps ih =>
    simp only [chainB', Bool.and_eq_true] at h
    simp only [chainB, Bool.and_eq_true]
    exact ⟨⟨valid_transfer hk h.1.1,h.1.2⟩,ih h.2⟩

def rowB' (known : List Nat) : Nat × List Nat → Bool
  | (_,[]) => false
  | (d,q::ps) => validB known q && decide ((4^d+1)%q=0) && chainB' known q ps

theorem row_transfer {known : List Nat} (hk : Checked known) (r : Nat × List Nat)
    (h : rowB' known r=true) : rowB r=true := by
  obtain ⟨d,ps⟩ := r
  cases ps with
  | nil => exact h
  | cons q ps =>
    simp only [rowB', Bool.and_eq_true] at h
    simp only [rowB, Bool.and_eq_true]
    exact ⟨⟨valid_transfer hk h.1.1,h.1.2⟩,chain_transfer hk h.2⟩

end Repeated41TailPratt
