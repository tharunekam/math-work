import W51SponsorTemporalConfigurations

/-! Realize every cyclic ternary state as the full space-time history of a
unique Rule 30 row returning at T+p to its state at T. -/
namespace W51.SponsorCyclicRealization

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30Jen (rule)
open W51.BilateralFiniteMap (iter iter_add Cyclic Chain)
open W51.SponsorTemporalConfigurations (Word turn symbol view active westDigit nextTime signature Returns code)

private theorem orbit_chain {α : Type} (f : α → α) (s : α) (onCycle : Cyclic f s) :
    ∃ g : Int → α, g 0=s ∧ Chain f g := by
  obtain ⟨m,pos,loop⟩ := onCycle
  let rev := fun y => iter f y (m-1)
  have inv (y : α) (fixed : iter f y m=y) : f (rev y)=y := by
    change iter f y (m-1+1)=y
    rwa [show m-1+1=m by omega]
  have stays (y : α) (fixed : iter f y m=y) : iter f (rev y) m=rev y := by
    change iter f (iter f y (m-1)) m=iter f y (m-1)
    rw [←iter_add,show m-1+m=m+(m-1) by omega,iter_add,fixed]
  have live (n : Nat) : iter f (iter rev s n) m=iter rev s n := by
    induction n with
    | zero => exact loop
    | succ n ih => exact stays _ ih
  let g : Int → α := fun i => match i with
    | .ofNat n => iter rev s n
    | .negSucc n => iter f s (n+1)
  refine ⟨g,rfl,fun i => ?_⟩
  cases i with
  | ofNat n => exact inv _ (live n)
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n => rfl

private theorem active_sym (a b : Bool) : active (symbol a b)=a := by cases a <;> cases b <;> rfl
private theorem view_sym (a b : Bool) : view (symbol a b)=(a || b) := by cases a <;> cases b <;> rfl

private theorem next_rule (a b : Fin 3) (e : Bool) (valid : view a=(active a || e)) :
    rule (active (westDigit a b)) (active a) e=active b := by
  change rule (active (symbol (xor (active b) (view a)) (active a))) (active a) e=active b
  rw [active_sym,valid]
  cases active a <;> cases active b <;> cases e <;> rfl

private theorem symbol_of_views : ∀ d : Fin 3, symbol (active d) (view d)=d := by decide

private theorem symbol_compatible (d : Fin 3) (e : Bool) (ok : view d=(active d || e)) :
    symbol (active d) e=d := by
  have eq := symbol_of_views d
  rw [ok] at eq
  cases b : active d <;> simpa [b,symbol] using eq

/-- Every bilateral trajectory of temporal signatures is physically realized.
The center and the mask together recover the east bit precisely at white times. -/
theorem realize_chain {T p : Nat} (positive : 0<p) (g : Int → Word (T+p))
    (chain : Chain (turn T p positive) g) :
    ∃ x : Int → Bool, Returns x T p ∧ ∀ i, signature x (T+p) i=g i := by
  let at0 : Fin (T+p) := ⟨0,by omega⟩
  let x := fun i => active (g i at0)
  have step (i : Int) (t : Fin (T+p)) :
      westDigit (g (i+1) t) (g (i+1) (nextTime T p positive t))=g i t := congrFun (chain i) t
  have masks (i : Int) (t : Fin (T+p)) : view (g i t)=(active (g i t) || active (g (i+1) t)) := by
    rw [←step i t]
    change view (symbol _ _)=(active (symbol _ _) || _)
    rw [active_sym,view_sym]
  have physical (i : Int) (t : Fin (T+p)) :
      rule (active (g (i-1) t)) (active (g i t)) (active (g (i+1) t))=
      active (g i (nextTime T p positive t)) := by
    have pred := step (i-1) t
    rw [show i-1+1=i by omega] at pred
    rw [←pred]
    exact next_rule _ _ _ (masks i t)
  have row (n : Nat) (hn : n<T+p) (i : Int) : evol x n i=active (g i ⟨n,hn⟩) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have earlier : n<T+p := by omega
      change rule (evol x n (i-1)) (evol x n i) (evol x n (i+1))=_
      rw [ih earlier,ih earlier,ih earlier]
      have eq := physical i (⟨n,earlier⟩ : Fin (T+p))
      simpa only [nextTime,dite_eq_left hn] using eq
  have returned : Returns x T p := by
    funext i
    let n := T+p-1
    have early : n<T+p := by dsimp [n]; omega
    have last : n+1=T+p := by dsimp [n]; omega
    rw [show evol x (T+p) i=evol x (n+1) i by rw [last]]
    change rule (evol x n (i-1)) (evol x n i) (evol x n (i+1))=_
    rw [row n early,row n early,row n early,row T (by omega)]
    have eq := physical i (⟨n,early⟩ : Fin (T+p))
    simpa only [nextTime,dite_eq_right (show ¬ n+1<T+p by omega)] using eq
  refine ⟨x,returned,fun i => ?_⟩
  funext t
  change symbol (evol x t.val i) (evol x t.val (i+1))=g i t
  rw [row t.val t.isLt,row t.val t.isLt]
  exact symbol_compatible _ _ (masks i t)

/-- Exact classification: a ternary signature occurs if and only if
it belongs to a spatial cycle of the explicit sideways map. -/
theorem exists_iff_cyclic {T p : Nat} (positive : 0<p) (s : Word (T+p)) :
    (∃ x : Int → Bool, Returns x T p ∧ signature x (T+p) 0=s) ↔ Cyclic (turn T p positive) s := by
  constructor
  · rintro ⟨x,back,rfl⟩
    obtain ⟨k,pos,_,loop⟩ := W51.BilateralFiniteMap.local_cycle
      (W51.SponsorTemporalConfigurations.signature_chain positive back) code _
      W51.SponsorTemporalConfigurations.code_lt W51.SponsorTemporalConfigurations.code_injective 0
    exact ⟨k,pos,loop⟩
  · intro h
    obtain ⟨g,start,chain⟩ := orbit_chain _ s h
    obtain ⟨x,back,all⟩ := realize_chain positive g chain
    exact ⟨x,back,(all 0).trans start⟩

theorem unique_at_code {T p : Nat} (positive : 0<p) (s : Word (T+p))
    (cyclic : Cyclic (turn T p positive) s) :
    ∃ x : Int → Bool, Returns x T p ∧ signature x (T+p) 0=s ∧
      ∀ y : Int → Bool, Returns y T p → signature y (T+p) 0=s → y=x := by
  obtain ⟨x,back,id⟩ := (exists_iff_cyclic positive s).mpr cyclic
  exact ⟨x,back,id,fun y b e => W51.SponsorTemporalConfigurations.code_determines_row positive b back
    (congrArg code (e.trans id.symm))⟩

#print axioms realize_chain
#print axioms exists_iff_cyclic
#print axioms unique_at_code
end W51.SponsorCyclicRealization
