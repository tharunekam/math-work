import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-! # A context-free ternary language with three independent parameters -/

namespace W69Grammar

def zeros (n : ℕ) : List ℕ := List.replicate (6 * n) 0
def wrap (n : ℕ) (w : List ℕ) : List ℕ := zeros n ++ w ++ zeros n
def pair (n : ℕ) : List ℕ := wrap n [1]
def body (b c : ℕ) : List ℕ := [1] ++ pair c ++ [1] ++ pair b ++ [1]
def word (a b c : ℕ) : List ℕ := 1 :: wrap a (body b c)

theorem word_length (a b c : ℕ) : (word a b c).length = 12 * (a+b+c) + 6 := by
  simp [word, wrap, body, pair, zeros]
  omega

/-- Evaluation of the most-significant-digit-first word at base three. -/
theorem word_value (a b c : ℕ) :
    Nat.ofDigits 3 (word a b c).reverse =
      3^(6*a) + 3^(6*(a+b)+1) + 3^(6*(a+2*b)+2) +
      3^(6*(a+2*b+c)+3) + 3^(6*(a+2*b+2*c)+4) +
      3^(6*(2*a+2*b+2*c)+5) := by
  simp [word, wrap, body, pair, zeros, List.reverse_cons, List.reverse_append,
    Nat.ofDigits_append, Nat.ofDigits_cons, two_mul, mul_add, pow_add]
  ring

/-- The grammar words have no leading zero, and their only digits are zero and one. -/
theorem word_canonical (a b c : ℕ) :
    (Nat.digits 3 (Nat.ofDigits 3 (word a b c).reverse)).reverse = word a b c := by
  rw [Nat.digits_ofDigits 3 (by decide)]
  · simp
  · intro d hd
    have h₀₁ : d = 0 ∨ d = 1 := by
      simp [word, wrap, body, pair, zeros] at hd
      tauto
    omega
  · intro h
    simp [word, List.reverse_cons]

inductive NT where
  | start | outer | middle
  deriving DecidableEq

private abbrev S := Symbol ℕ NT
private abbrev R := ContextFreeRule ℕ NT
private def ts (w : List ℕ) : List S := w.map Symbol.terminal
private def var (n : NT) : S := .nonterminal n
private def one : S := .terminal 1
private def loopRule (n : NT) : R := ⟨n, ts (zeros 1) ++ [var n] ++ ts (zeros 1)⟩
private def startRule : R := ⟨.start, [one, var .outer]⟩
private def splitRule : R := ⟨.outer, [one, var .middle, one, var .middle, one]⟩
private def endRule : R := ⟨.middle, [one]⟩

/-- The two occurrences of the middle nonterminal choose independent loop counts. -/
def grammar : ContextFreeGrammar ℕ where
  NT := NT
  initial := .start
  rules := {startRule, loopRule .outer, splitRule, loopRule .middle, endRule}

private def meaning : S → List ℕ → Prop
  | .terminal d, w => w = [d]
  | .nonterminal .start, w => ∃ a b c, w = word a b c
  | .nonterminal .outer, w => ∃ a b c, w = wrap a (body b c)
  | .nonterminal .middle, w => ∃ n, w = pair n

private def reads : List S → List ℕ → Prop
  | [], w => w = []
  | x :: xs, w => ∃ u v, meaning x u ∧ reads xs v ∧ w = u ++ v

private theorem reads_append (x y : List S) (w : List ℕ) :
    reads (x ++ y) w ↔ ∃ u v, reads x u ∧ reads y v ∧ w = u ++ v := by
  induction x generalizing w with
  | nil => simp [reads]
  | cons z x ih =>
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨u, v, hu, hv, rfl⟩ := (ih b).mp hb
      exact ⟨a ++ u, v, ⟨a, u, ha, hu, rfl⟩, hv, (List.append_assoc ..).symm⟩
    · rintro ⟨u, v, ⟨a, b, ha, hb, rfl⟩, hv, rfl⟩
      exact ⟨a, b ++ v, ha, (ih _).mpr ⟨b, v, hb, hv, rfl⟩, List.append_assoc ..⟩

private theorem reads_ts (u w : List ℕ) : reads (ts u) w ↔ w = u := by
  induction u generalizing w with
  | nil => rfl
  | cons d u ih =>
    change (∃ v t, v = [d] ∧ reads (ts u) t ∧ w = v ++ t) ↔ _
    simp [ih]

private theorem wrap_succ (n : ℕ) (u : List ℕ) :
    wrap (n+1) u = zeros 1 ++ wrap n u ++ zeros 1 := by
  have hl : zeros (n+1) = zeros 1 ++ zeros n := by
    simp [zeros, ← List.replicate_add]
    omega
  have hr : zeros (n+1) = zeros n ++ zeros 1 := by
    simp [zeros, ← List.replicate_add, Nat.mul_add]
  simp only [wrap]
  rw [hl]
  have comm : zeros 1 ++ zeros n = zeros n ++ zeros 1 := hl.symm.trans hr
  conv_lhs => rhs; rw [comm]
  simp [List.append_assoc]

private theorem rule_sound (r : R) (hr : r ∈ grammar.rules) (w : List ℕ)
    (h : reads r.output w) : meaning (var r.input) w := by
  simp only [grammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨d, v, hd, ⟨u, t, ⟨a,b,c,hu⟩, ht, hv⟩, hw⟩ := h
    exact ⟨a,b,c,by simpa [word, meaning, one, reads] using
      (show w = [1] ++ wrap a (body b c) from by
        change d = [1] at hd
        change t = [] at ht
        simp_all)⟩
  · have hh := (reads_append _ _ w).mp h
    obtain ⟨v, t, hv, ht, rfl⟩ := hh
    obtain ⟨l, u, hl, hu, rfl⟩ := (reads_append _ _ v).mp hv
    rw [reads_ts] at ht hl
    obtain ⟨u',e,⟨a,b,c,he⟩,hn,hu'⟩ := hu
    change e = [] at hn
    exact ⟨a+1,b,c,by simp_all [wrap_succ]⟩
  · obtain ⟨d₁,v₁,hd₁,⟨u₁,v₂,⟨c,hc⟩,⟨d₂,v₃,hd₂,⟨u₂,v₄,⟨b,hb⟩,⟨d₃,e,hd₃,hn,h₄⟩,h₃⟩,h₂⟩,h₁⟩,hw⟩ := h
    change d₁ = [1] at hd₁
    change d₂ = [1] at hd₂
    change d₃ = [1] at hd₃
    change e = [] at hn
    exact ⟨0,b,c,by simp_all [wrap, zeros, body, List.append_assoc]⟩
  · obtain ⟨v,t,hv,ht,rfl⟩ := (reads_append _ _ w).mp h
    obtain ⟨l,u,hl,hu,rfl⟩ := (reads_append _ _ v).mp hv
    rw [reads_ts] at ht hl
    obtain ⟨u',e,⟨n,he⟩,hn,hu'⟩ := hu
    change e = [] at hn
    exact ⟨n+1,by simp_all [pair,wrap_succ]⟩
  · obtain ⟨d,t,hd,ht,hw⟩ := h
    change d = [1] at hd
    change t = [] at ht
    exact ⟨0,by simp_all [pair,wrap,zeros]⟩

private theorem backwards {x y : List S} (h : grammar.Produces x y) (w : List ℕ)
    (hy : reads y w) : reads x w := by
  obtain ⟨r, hr, p, q, rfl, rfl⟩ :=
    (show ∃ r ∈ grammar.rules, ∃ p q,
      x = p ++ [var r.input] ++ q ∧ y = p ++ r.output ++ q from by
      obtain ⟨r,hr,rew⟩ := h
      exact ⟨r,hr,rew.exists_parts⟩)
  obtain ⟨v,t,hv,ht,rfl⟩ := (reads_append _ _ w).mp hy
  obtain ⟨a,b,ha,hb,rfl⟩ := (reads_append _ _ v).mp hv
  exact (reads_append _ _ _).mpr ⟨a++b,t,
    (reads_append _ _ _).mpr ⟨a,b,ha,⟨b,[],rule_sound r hr b hb,rfl,by simp⟩,rfl⟩,ht,rfl⟩

private theorem apply_rule (r : R) (hr : r ∈ grammar.rules) :
    grammar.Derives [var r.input] r.output :=
  ContextFreeGrammar.Produces.single ⟨r,hr,ContextFreeRule.Rewrites.input_output⟩

private theorem loops (x : NT) (hr : loopRule x ∈ grammar.rules) (u : List ℕ)
    (hu : grammar.Derives [var x] (ts u)) (n : ℕ) :
    grammar.Derives [var x] (ts (wrap n u)) := by
  induction n with
  | zero => simpa [wrap,zeros] using hu
  | succ n ih =>
    have h := ContextFreeGrammar.Derives.trans (apply_rule _ hr)
      ((ih.append_left (ts (zeros 1))).append_right (ts (zeros 1)))
    simpa [loopRule,wrap_succ,ts,List.map_append] using h

private theorem middle_derives (n : ℕ) : grammar.Derives [var .middle] (ts (pair n)) := by
  apply loops .middle (by simp [grammar]) [1] _ n
  exact apply_rule endRule (by simp [grammar])

private theorem body_derives (b c : ℕ) : grammar.Derives [var .outer] (ts (body b c)) := by
  have h := apply_rule splitRule (by simp [grammar])
  have hc := ((middle_derives c).append_left [one]).append_right [one,var .middle,one]
  have hb := ((middle_derives b).append_left ([one] ++ ts (pair c) ++ [one])).append_right [one]
  apply h.trans
  apply hc.trans
  simpa [splitRule,ts,one,body,List.append_assoc] using hb

theorem mem_language_iff (w : List ℕ) :
    w ∈ grammar.language ↔ ∃ a b c, w = word a b c := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro deriv
    have pre {x y : List S} (h : grammar.Derives x y) : reads y w → reads x w := by
      induction h with
      | refl => exact id
      | tail _ h ih => exact fun hy => ih (backwards h w hy)
    obtain ⟨u,t,⟨a,b,c,hu⟩,ht,hw⟩ := pre deriv ((reads_ts w w).mpr rfl)
    change t = [] at ht
    exact ⟨a,b,c,by simp_all⟩
  · rintro ⟨a,b,c,rfl⟩
    have h := loops .outer (by simp [grammar]) _ (body_derives b c) a
    exact (apply_rule startRule (by simp [grammar])).trans (h.append_left [one])

theorem language_is_context_free :
    (show Language ℕ from {w | ∃ a b c, w = word a b c}).IsContextFree := by
  refine ⟨grammar, ?_⟩
  ext w
  exact mem_language_iff w

end W69Grammar
