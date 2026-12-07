module
prelude
public import DigitEdgeLabels

@[expose] public section
namespace Erdos41.DigitEdgeCode

/-- A nonempty pair of opposed, disjoint edge multisets with equal
row and column margins, using at most h edges of either color. -/
def NoShortTrade (h : Nat) (E : Edge → Prop) : Prop :=
  ∀u v : List Edge, (∀e∈u,E e) → (∀e∈v,E e) → 0<u.length → u.length≤h →
    u.length=v.length → (∀e,e∈u → e∈v → False) →
    (u.map Prod.fst).Perm (v.map Prod.fst) → (u.map Prod.snd).Perm (v.map Prod.snd) → False

private theorem extract {α : Type} (e : α) (l : List α) (mem : e∈l) :
    ∃r : List α,l.Perm (e::r) := by
  induction l with
  | nil => cases mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with same | tail
    · subst a
      exact ⟨as,List.Perm.refl _⟩
    · obtain ⟨r,hr⟩ := ih tail
      exact ⟨a::r,(hr.cons a).trans (List.Perm.swap _ _ _)⟩

private theorem down (k : Nat) (E : Edge → Prop) (higher : MarginsUnique (k+1) E) :
    MarginsUnique k E := by
  intro u v eu ev lu lv lx ly
  cases u with
  | nil =>
    have zero : v.length=0 := lv.trans lu.symm
    cases v with
    | nil => exact List.Perm.refl _
    | cons b bs => simp at zero
  | cons a as =>
    have inside (l : List Edge) (ok : ∀e∈l,E e) : ∀e∈a::l,E e := by
      intro e he
      rcases List.mem_cons.mp he with rfl | tail
      · exact eu _ (.head _)
      · exact ok e tail
    apply List.Perm.cons_inv
    exact higher (a::a::as) (a::v) (inside _ eu) (inside _ ev)
      (by simp only [List.length_cons] at lu ⊢; omega)
      (by simp only [List.length_cons,lv])
      (lx.cons a.1) (ly.cons a.2)

private theorem smaller (h k : Nat) (E : Edge → Prop) (le : k≤h) :
    MarginsUnique h E → MarginsUnique k E := by
  have split : ∃d : Nat, h = k + d := ⟨h-k, by omega⟩
  obtain ⟨d,rfl⟩ := split
  clear le
  induction d with
  | zero => exact fun x => x
  | succ d ih => exact fun higher => ih (down _ E higher)

private theorem from_trade (h : Nat) (E : Edge → Prop) (free : NoShortTrade h E)
    (n : Nat) : ∀ u v : List Edge, u.length=n → v.length=n → n≤h →
    (∀e∈u,E e) → (∀e∈v,E e) →
    (u.map Prod.fst).Perm (v.map Prod.fst) → (u.map Prod.snd).Perm (v.map Prod.snd) → u.Perm v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v lu lv bounded eu ev lx ly
    rcases Classical.em (∃e,e∈u ∧ e∈v) with both | disjoint
    · obtain ⟨e,hu,hv⟩ := both
      obtain ⟨s,us⟩ := extract e u hu
      obtain ⟨t,vt⟩ := extract e v hv
      have lenS := us.length_eq
      have lenT := vt.length_eq
      simp only [List.length_cons] at lenS lenT
      have sub (r : List Edge) (orig : List Edge) (p : orig.Perm (e::r))
          (ok : ∀a∈orig,E a) : ∀a∈r,E a :=
        fun a ha => ok a (p.mem_iff.mpr (.tail _ ha))
      have left := (us.map Prod.fst).symm.trans (lx.trans (vt.map Prod.fst))
      have right := (us.map Prod.snd).symm.trans (ly.trans (vt.map Prod.snd))
      have tail := ih s.length (by omega) s t rfl (by omega) (by omega)
        (sub s u us eu) (sub t v vt ev) left.cons_inv right.cons_inv
      exact us.trans ((tail.cons e).trans vt.symm)
    · cases u with
      | nil =>
        have zero : v.length=0 := lv.trans lu.symm
        cases v with
        | nil => exact List.Perm.refl _
        | cons a as => simp at zero
      | cons a as =>
        exact False.elim (free _ _ eu ev (Nat.zero_lt_succ _) (by omega)
          (lu.trans lv.symm) (fun e he hf => disjoint ⟨e,he,hf⟩) lx ly)

theorem margins_iff_no_short_trade (h : Nat) (E : Edge → Prop) :
    MarginsUnique h E ↔ NoShortTrade h E := by
  constructor
  · intro margins u v eu ev positive bounded len disjoint lx ly
    have pr := smaller h u.length E bounded margins u v eu ev rfl len.symm lx ly
    cases u with
    | nil => cases positive
    | cons a as =>
      exact disjoint a (.head _) (pr.mem_iff.mp (.head _))
  · intro free u v eu ev lu lv lx ly
    exact from_trade h E free h u v lu lv (Nat.le_refl _) eu ev lx ly

end Erdos41.DigitEdgeCode
#print axioms Erdos41.DigitEdgeCode.margins_iff_no_short_trade
