module
prelude
public import TargetGapWalk

@[expose] public section
namespace Erdos41.TargetGapPaths
open TargetGapCertificate TargetGapWalk

def NoZero (F : Nat) (s : State) (ts : List Step) : Prop :=
  ∀ pre post, ts=pre++post → total F s pre≠0

def Caps (c : Config) (s : State) (ts : List Step) : Prop :=
  ∀ k,c.perSign=some k → s.positive+count true ts≤k ∧ s.negative+count false ts≤k

def SameGap (ts : List Step) : Prop :=
  ∀ u∈ts,∀ v∈ts,u.gap=v.gap → u.plus=v.plus

theorem feasible_of_prefixes (c : Config) (F : Nat) (s : State) (ts : List Step)
    (sF : s.gap≤F) (len : ts.length≤s.remaining)
    (ranges : ∀ u∈ts,s.gap≤u.gap ∧ u.gap≤F)
    (sorted : ts.Pairwise (fun u v => u.gap≤v.gap))
    (colors : SameGap ts) (joined : ∀ k,c.perSign=some k → ∀ u∈ts,u.gap=s.gap → u.plus=s.lastPlus)
    (caps : Caps c s ts) (clean : NoZero F s ts) : feasible c F s ts := by
  induction ts generalizing s with
  | nil => exact sF
  | cons t ts ih =>
    have tr:=ranges t (by simp)
    have before:=List.pairwise_cons.mp sorted
    have active : 0<s.remaining := by simp only [List.length_cons] at len; omega
    have ord (u : Step) (hu : u∈t::ts) : t.gap≤u.gap ∧ u.gap≤F := by
      constructor
      · rcases List.mem_cons.mp hu with rfl|hu
        · exact Nat.le_refl _
        · exact before.1 u hu
      · exact (ranges u hu).2
    have budget : (if 0<s.value then count false (t::ts) else count true (t::ts))≤opposite c s := by
      cases mode : c.perSign with
      | none =>
        have short (b : Bool) (ls : List Step) : count b ls≤ls.length := by
          induction ls with
          | nil => simp [count]
          | cons u us ih => simp only [count,List.length_cons]; split <;> omega
        simp only [opposite,mode]
        split <;> exact Nat.le_trans (short _ _) len
      | some k =>
        have ok:=caps k mode
        simp only [opposite,mode]
        split <;> omega
    have accept : allowed c s t.gap t.plus=true := by
      cases mode : c.perSign with
      | none => simp [allowed,mode]
      | some k =>
        have ok:=caps k mode
        have tie : s.gap<t.gap ∨ s.lastPlus=t.plus := by
          by_cases e : t.gap=s.gap
          · exact Or.inr (joined k mode t (by simp) e).symm
          · exact Or.inl (by omega)
        cases b : t.plus <;> simp only [allowed,mode,b,count,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at ok ⊢
        all_goals simp [b] at tie
        all_goals simp [tie] <;> omega
    have nz : (next s t.gap t.plus).value≠0 := by
      intro zero
      have bad:=clean [t] ts rfl
      have eq_:=total_step F s t [] tr.1 tr.2
      exact bad (eq_.trans (by simp [total,mass,zero]))
    refine ⟨active,tr.1,ord,budget,accept,nz,?_⟩
    apply ih
    · exact tr.2
    · change ts.length≤s.remaining-1
      simp only [List.length_cons] at len
      omega
    · exact fun u hu => ord u (List.mem_cons_of_mem t hu)
    · exact before.2
    · exact fun u hu v hv => colors u (List.mem_cons_of_mem t hu) v (List.mem_cons_of_mem t hv)
    · intro k mode u hu tie
      exact colors u (List.mem_cons_of_mem t hu) t (by simp) tie
    · intro k mode
      have old:=caps k mode
      cases b : t.plus <;> simpa [next,count,b,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old
    · intro pre post eqn
      have old:=clean (t::pre) post (by rw [eqn]; rfl)
      exact (total_step F s t pre tr.1 tr.2) ▸ old

end Erdos41.TargetGapPaths
#print axioms Erdos41.TargetGapPaths.feasible_of_prefixes
