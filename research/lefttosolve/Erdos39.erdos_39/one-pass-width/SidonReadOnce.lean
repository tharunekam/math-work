prelude
import Init.Classical
import Init.Omega

namespace DenseSidon.ReadOnce

/-- Four crossed sums, with unequal row parameters, force equal column parameters. -/
theorem rectangle {P : Nat → Prop}
    (sid : ∀ a b c d, P a → P b → P c → P d → a+b=c+d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    {a b x y : Nat} (hab : a ≠ b)
    (hax : P (a+x)) (hby : P (b+y)) (hay : P (a+y)) (hbx : P (b+x)) : x = y := by
  have h := sid _ _ _ _ hax hby hay hbx (by omega)
  cases h with
  | inl e => omega
  | inr e => omega

private theorem boundary (P : Nat → Prop) (first : P 0) :
    ∀ n, ¬ P n → ∃ i, i < n ∧ P i ∧ ¬ P (i+1) := by
  intro n
  induction n with
  | zero => intro h; exact False.elim (h first)
  | succ n ih =>
    intro h
    cases Classical.em (P n) with
    | inl a => exact ⟨n, Nat.lt_succ_self _, a, h⟩
    | inr a =>
      obtain ⟨i, hi, p, q⟩ := ih a
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self _), p, q⟩

/-- At a cut in a digit-reading program, the value is the sum of the
contributions from digits already read and digits still to read. An accepting
prefix and suffix can be spliced whenever their boundary states agree. The
interface permits arbitrary fixed reading order and length-dependent transitions. -/
structure Program (W : Type) (n states radix : Nat) where
  value : W → Nat
  faithful : ∀ {u v}, value u = value v → u = v
  prefixValue : W → Nat → Nat
  suffixValue : W → Nat → Nat
  value_split : ∀ w i, value w = prefixValue w i + suffixValue w i
  start : ∀ w, prefixValue w 0 = 0
  finish : ∀ w, suffixValue w n = 0
  state : W → Nat → Fin states
  digit : W → Nat → Fin radix
  same_step : ∀ u v i, state u i = state v i → digit u i = digit v i →
    state u (i+1) = state v (i+1)
  same_prefix_step : ∀ u v i, prefixValue u i = prefixValue v i →
    digit u i = digit v i → prefixValue u (i+1) = prefixValue v (i+1)
  splice : ∀ u v i, state u i = state v i →
    ∃ w, value w = prefixValue u i + suffixValue v i

/-- Every accepted word has a distinct slot, either one labeled edge of a
layer or one state at the end. The slot set has cardinality n*states*radix+states. -/
theorem inject_into_edges {W : Type} {n states radix : Nat} (g : Program W n states radix)
    (sid : ∀ a b c d : W, g.value a + g.value b = g.value c + g.value d →
      (g.value a = g.value c ∧ g.value b = g.value d) ∨
      (g.value a = g.value d ∧ g.value b = g.value c)) :
    ∃ tag : W → Sum (Fin n × Fin states × Fin radix) (Fin states),
      ∀ u v, tag u = tag v → u = v := by
  let U := fun w i => ∀ v, g.state w i = g.state v i → g.prefixValue w i = g.prefixValue v i
  have uniq_suf (w v : W) (i : Nat) (hv : g.state w i = g.state v i) (neg : ¬ U w i) :
      g.suffixValue w i = g.suffixValue v i := by
    obtain ⟨t, ht⟩ := Classical.not_forall.mp neg
    have ew : g.state w i = g.state t i := Classical.byContradiction fun h => ht (fun e => False.elim (h e))
    have en : g.prefixValue w i ≠ g.prefixValue t i := fun e => ht (fun _ => e)
    obtain ⟨a, ha⟩ := g.splice w w i rfl
    obtain ⟨b, hb⟩ := g.splice t v i (ew.symm.trans hv)
    obtain ⟨c, hc⟩ := g.splice w v i hv
    obtain ⟨d, hd⟩ := g.splice t w i ew.symm
    have e := sid a b c d (by rw [ha,hb,hc,hd]; omega)
    rw [ha,hb,hc,hd] at e
    cases e with
    | inl e => omega
    | inr e => omega
  let Slot := Sum (Fin n × Fin states × Fin radix) (Fin states)
  let fits (w : W) : Slot → Prop
    | .inl (t,s,b) => U w t ∧ ¬ U w (t.val+1) ∧ g.state w t = s ∧ g.digit w t = b
    | .inr s => U w n ∧ g.state w n = s
  have select (w : W) : ∃ z, fits w z := by
    cases Classical.em (U w n) with
    | inl h => exact ⟨.inr (g.state w n), h, rfl⟩
    | inr h =>
      obtain ⟨i, hi, yes, no⟩ := boundary (U w)
        (fun v _ => (g.start _).trans (g.start v).symm) n h
      exact ⟨.inl (⟨i,hi⟩,g.state w i,g.digit w i),yes,no,rfl,rfl⟩
  let tag := fun w => Classical.choose (select w)
  have spec (w : W) : fits w (tag w) := Classical.choose_spec (select w)
  refine ⟨tag, ?_⟩
  intro u v same
  have rangeU := spec u
  have rangeV := spec v
  rw [← same] at rangeV
  cases et : tag u with
  | inr s =>
    rw [et] at rangeU rangeV
    obtain ⟨hu, su⟩ := rangeU
    obtain ⟨_, sv⟩ := rangeV
    have e := hu v (su.trans sv.symm)
    exact g.faithful (by rw [g.value_split u n,g.value_split v n,e,g.finish u,g.finish v])
  | inl edge =>
    rw [et] at rangeU rangeV
    obtain ⟨i,s,b⟩ := edge
    obtain ⟨hu, nu, su, bu⟩ := rangeU
    obtain ⟨_, _, sv, bv⟩ := rangeV
    have es := su.trans sv.symm
    have eb := bu.trans bv.symm
    have e := g.same_prefix_step u v i (hu v es) eb
    have f := uniq_suf u v (i.val+1) (g.same_step u v i es eb) nu
    exact g.faithful (by rw [g.value_split u (i.val+1),g.value_split v (i.val+1),e,f])

#print axioms rectangle
#print axioms inject_into_edges
end DenseSidon.ReadOnce
