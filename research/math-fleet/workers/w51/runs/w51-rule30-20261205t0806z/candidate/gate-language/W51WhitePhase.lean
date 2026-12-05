import W51GateLanguage

namespace W51.GateLanguage

/-- Observe a single residue of a proposed p-tick clock. -/
def sectionAt (b : Nat → Bool) (p r k : Nat) : Bool := b (r+p*k)

private theorem scale {b : Nat → Bool} {A p : Nat} (h : Repeats b A p)
    (j t : Nat) (late : A≤t) : b (t+p*j)=b t := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,h (t+p*j) (by omega),ih]

/-- A finite interleaving of eventually periodic sequences is eventually
periodic, even when their individual onsets and periods differ. -/
theorem interleave (b : Nat → Bool) (p : Nat) (hp : 0<p)
    (allPhases : ∀ r, r<p → EventuallyPeriodic (sectionAt b p r)) : EventuallyPeriodic b := by
  have common (i : Nat) (hi : i≤p) : ∃ A q, 0<q ∧ ∀ r, r<i → Repeats (sectionAt b p r) A q := by
    induction i with
    | zero => exact ⟨0,1,by decide,fun r h => False.elim (by omega)⟩
    | succ i ih =>
      obtain ⟨A,q,pos,common⟩ := ih (by omega)
      obtain ⟨B,m,hpos,last⟩ := allPhases i (by omega)
      refine ⟨max A B,q*m,Nat.mul_pos pos hpos,?_⟩
      intro r hr t late
      by_cases h : r<i
      · exact scale (common r h) m t (Nat.le_trans (Nat.le_max_left A B) late)
      · have eq : r=i := by omega
        rw [eq,Nat.mul_comm q m]
        exact scale last q t (Nat.le_trans (Nat.le_max_right A B) late)
  obtain ⟨A,q,hq,same⟩ := common p (Nat.le_refl _)
  refine ⟨A*p,p*q,Nat.mul_pos hp hq,?_⟩
  intro t ht
  have large : A≤t/p := (Nat.le_div_iff_mul_le hp).mpr ht
  have before := Nat.mod_add_div t p
  have after : t%p+p*(t/p+q)=t+p*q := by rw [Nat.mul_add,← Nat.add_assoc,before]
  have e := same (t%p) (Nat.mod_lt t hp) (t/p) large
  simpa only [sectionAt,after,before] using e

/-- A putative positive center clock has a permanently white phase on
which the eastern neighbor, observed once per complete center period,
is itself not eventually periodic. -/
theorem aperiodic_white_phase (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p) :
    ∃ r, r<p ∧ (∀ k, s (N+(r+p*k)) 0=false) ∧
      ¬ EventuallyPeriodic (fun k => s (N+(r+p*k)) 1) := by
  let gate (t : Nat) := s (N+t) 0 || s (N+t) 1
  have non : ¬ EventuallyPeriodic gate := by
    rintro ⟨A,q,hq,g⟩
    apply physical_gate_aperiodic s start update ⟨N,p,hp,center⟩
    refine ⟨N+A,q,hq,?_⟩
    intro t ht
    have lo : N+(t-N)=t := by omega
    have hi : N+(t-N+q)=t+q := by omega
    simpa only [gate,lo,hi] using g (t-N) (by omega)
  have phase : ∃ r, r<p ∧ ¬ EventuallyPeriodic (sectionAt gate p r) := by
    apply Classical.byContradiction
    intro missing
    apply non (interleave gate p hp ?_)
    exact fun r hr => Classical.byContradiction (fun q => missing ⟨r,hr,q⟩)
  obtain ⟨r,hr,diff⟩ := phase
  have same (k : Nat) : s (N+(r+p*k)) 0=s (N+r) 0 := by
    rw [← Nat.add_assoc]
    exact scale center k (N+r) (by omega)
  have white : s (N+r) 0=false := by
    cases b : s (N+r) 0 with
    | false => rfl
    | true =>
      apply False.elim
      apply diff
      exact ⟨0,1,by decide,fun t _ => by simp only [sectionAt,gate,same,b,Bool.true_or]⟩
  refine ⟨r,hr,fun k => (same k).trans white,?_⟩
  intro east
  apply diff
  have eq : sectionAt gate p r = (fun k => s (N+(r+p*k)) 1) := by
    funext k
    simp only [sectionAt,gate,same,white,Bool.false_or]
  exact eq.symm ▸ east

#print axioms interleave
#print axioms aperiodic_white_phase
end W51.GateLanguage
