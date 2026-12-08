import InjectiveOriginalTerminalSources

namespace E138Regularity.Higher

/-- The combined volume of all genuinely doubly supported terminal sites
is bounded by the old prime itself. The larger volume of the child primes
is needed only when charging sites before the two support tests. -/
theorem OriginalQuarticGridTree.genuine_terminal_volume {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') :
    Nat.card D.GenuineTerminalSites≤p := by
  exact (Nat.card_le_card_of_injective D.terminalSource D.terminalSource_injective).trans_eq
    ((Nat.card_eq_fintype_card).trans (ZMod.card p))

def OriginalQuarticGridTree.HostTerminalSites {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (M : ℕ) :=
  {u : D.GenuineTerminalSites // 1≤(D.terminalSource u).val ∧ (D.terminalSource u).val≤M}

noncomputable def OriginalQuarticGridTree.hostSiteEmbedding {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (M : ℕ) :
    D.HostTerminalSites M ↪ Fin M where
  toFun u := ⟨(D.terminalSource u.val).val-1,by have h := u.property; omega⟩
  inj' := by
    intro u v eq
    apply Subtype.ext
    apply D.terminalSource_injective
    have reduced := congrArg (fun i : Fin M => i.val) eq
    change (D.terminalSource u.val).val-1=(D.terminalSource v.val).val-1 at reduced
    have hu := u.property.1
    have hv := v.property.1
    have valEq : (D.terminalSource u.val).val=(D.terminalSource v.val).val := by omega
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun t : ℕ => (t:ZMod p)) valEq

/-- On the original coloring interval, summing a per-site freezing error
epsilon over every actual supported terminal site costs at most epsilon M. -/
theorem OriginalQuarticGridTree.host_freezing_error {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β')
    (M : ℕ) (ε : ℝ) (ep : 0≤ε) :
    ε*(Nat.card (D.HostTerminalSites M):ℝ)≤ε*(M:ℝ) := by
  have count := Nat.card_le_card_of_injective (D.hostSiteEmbedding M) (D.hostSiteEmbedding M).injective
  have bound : Nat.card (D.HostTerminalSites M)≤M := count.trans_eq (by simp)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) ep

end E138Regularity.Higher
