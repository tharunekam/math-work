import W69Words
import Mathlib.Computability.ContextFreeGrammar

/-! # A context-free ternary language with three independent parameters -/

namespace W69Grammar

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
abbrev grammar : ContextFreeGrammar ℕ where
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
  have add (i j : ℕ) : zeros (i+j) = zeros i ++ zeros j := by
    unfold zeros
    rw [Nat.mul_add, List.replicate_add]
  have hr := add n 1
  have hl : zeros (n+1) = zeros 1 ++ zeros n := by
    rw [Nat.add_comm n 1]
    exact add 1 n
  calc
    wrap (n+1) u = (zeros 1 ++ zeros n) ++ u ++ (zeros n ++ zeros 1) :=
      congrArg₂ List.append (congrArg (fun z => z ++ u) hl) hr
    _ = _ := by simp [wrap,List.append_assoc]

private theorem rule_sound (r : R) (hr : r ∈ grammar.rules) (w : List ℕ)
    (h : reads r.output w) : meaning (var r.input) w := by
  have hc : r = startRule ∨ r = loopRule .outer ∨ r = splitRule ∨
      r = loopRule .middle ∨ r = endRule := by
    first
    | change r ∈ ({startRule,loopRule .outer,splitRule,loopRule .middle,endRule} : Finset R) at hr
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hr
    | change r ∈ ([startRule,loopRule .outer,splitRule,loopRule .middle,endRule] : List R) at hr
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hr
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨d, v, hd, ⟨u, t, ⟨a,b,c,hu⟩, ht, hv⟩, hw⟩ := h
    change d = [1] at hd
    change t = [] at ht
    refine ⟨a,b,c,?_⟩
    subst d
    subst t
    subst u
    subst v
    subst w
    simp [word]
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
    (show ∃ r : R, r ∈ grammar.rules ∧ ∃ p q : List S,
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
    simpa [loopRule,wrap_succ,ts,List.map_append,List.append_assoc] using h

private theorem middle_derives (n : ℕ) : grammar.Derives [var .middle] (ts (pair n)) := by
  apply loops .middle (by decide) [1] _ n
  exact apply_rule endRule (by decide)

private theorem body_derives (b c : ℕ) : grammar.Derives [var .outer] (ts (body b c)) := by
  have h := apply_rule splitRule (by decide)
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
    have h := loops .outer (by decide) _ (body_derives b c) a
    exact (apply_rule startRule (by decide)).trans (h.append_left [one])

theorem language_is_context_free :
    (show Language ℕ from {w | ∃ a b c, w = word a b c}).IsContextFree := by
  refine ⟨grammar, ?_⟩
  ext w
  exact mem_language_iff w

end W69Grammar
