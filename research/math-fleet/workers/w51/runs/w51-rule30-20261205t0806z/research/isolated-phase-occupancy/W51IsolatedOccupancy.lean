import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import W51AllIsolatedPhases
import W51ForcedPrefixes

namespace W51.IsolatedOccupancy
open W51.AllIsolatedPhases (off Clears clears_iff)
open W51.ForcedPrefixes (encode decode pad encode_decode decode_encode prefix_local)

def split {m p : Nat} (trace : Fin (m*p) → Bool) (r : Fin p) (i : Fin m) :=
  trace (finProdFinEquiv (i,r))

def join {m p : Nat} (rows : Fin p → Fin m → Bool) (t : Fin (m*p)) :=
  rows (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1

theorem split_join {m p : Nat} (rows : Fin p → Fin m → Bool) : split (join rows)=rows := by
  funext r i
  simp only [split,join,Equiv.symm_apply_apply]

theorem join_split {m p : Nat} (trace : Fin (m*p) → Bool) : join (split trace)=trace := by
  funext t
  exact congrArg trace (finProdFinEquiv.apply_symm_apply t)

theorem time_mod {m p : Nat} (r : Fin p) (i : Fin m) :
    (finProdFinEquiv (i,r)).val%p=r.val := by
  change (r.val+p*i.val)%p=r.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]

theorem criterion (m p : Nat) (hp : 2≤p) (a : Fin (m*p) → Bool) :
    Clears p (m*p) (pad a) ↔
      ∀ r : Fin p, split (encode off (m*p) a) r≠fun _ => true := by
  rw [clears_iff p (m*p) hp]
  constructor
  · intro every r constant
    obtain ⟨t,ht,phase,white⟩ := every r
    let u : Fin (m*p) := ⟨t,ht⟩
    let pair : Fin m × Fin p := finProdFinEquiv.symm u
    have last : pair.2=r := Fin.ext phase
    have eq : finProdFinEquiv (pair.1,r)=u := by
      rw [←last]
      exact finProdFinEquiv.apply_symm_apply u
    have val := congrFun constant pair.1
    change encode off (m*p) a (finProdFinEquiv (pair.1,r))=true at val
    change encode off (m*p) a u=false at white
    rw [eq,white] at val <;> contradiction
  · intro ok r
    by_contra missing
    apply ok r
    funext i
    let u := finProdFinEquiv (i,r)
    change encode off (m*p) a u=true
    cases e : encode off (m*p) a u with
    | true => rfl
    | false => exact False.elim (missing ⟨u.val,u.isLt,time_mod r i,e⟩)

/-- Window form with the two original R2 update equations. Higher initial
sites are arbitrary outside the tested causal cone. -/
theorem physical_iff (m p : Nat) (a : Fin (m*p) → Bool) :
    Clears p (m*p) (pad a) ↔
    ∀ (w : Nat → Bool) (X : Nat → Nat → Bool),
      (∀ t,w (t+p)=w t) → (∃ t,w t=true) → W51.AllIsolatedPhases.Isolated w →
      (∃ K, ∀ j,K≤j → X 0 j=false) →
      (∀ t,X (t+1) 0=xor (X t 1) (X t 0 || w t)) →
      (∀ t j,X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j)) →
      (∀ j : Fin (m*p),X 0 j.val=a j) →
      ∃ t,t<m*p ∧ w t=true ∧ X t 0=w (t+1) := by
  constructor
  · intro good w X clock black isolated _finite wall inner initial
    obtain ⟨t,ht,on,hit⟩ := good w clock black isolated
    have agree (j : Nat) (hj : j<m*p) : X 0 j=W51.ForcedHalf.simulate w (pad a) 0 j := by
      simpa only [W51.ForcedHalf.simulate,pad,dif_pos hj] using initial ⟨j,hj⟩
    have e := prefix_local (w:=w) (X:=X) (Y:=W51.ForcedHalf.simulate w (pad a))
      ⟨wall,inner⟩ (W51.ForcedHalf.simulate_evolves w _) (m*p) agree t 0 (by omega)
    exact ⟨t,ht,on,e.trans hit⟩
  · intro property w clock black isolated
    let X := W51.ForcedHalf.simulate w (pad a)
    have finite : ∃ K, ∀ j,K≤j → X 0 j=false := by
      refine ⟨m*p,?_⟩
      intro j hj
      change pad a j=false
      exact dif_neg (by omega)
    have init (j : Fin (m*p)) : X 0 j.val=a j := by
      change pad a j.val=a j
      exact dif_pos j.isLt
    have ev := W51.ForcedHalf.simulate_evolves w (pad a)
    exact property w X clock black isolated finite ev.1 ev.2 init

abbrev Column (m : Nat) := {v : Fin m → Bool // v≠fun _ => true}
abbrev Good (m p : Nat) := {a : Fin (m*p) → Bool // Clears p (m*p) (pad a)}

noncomputable def phaseEquiv (m p : Nat) (hp : 2≤p) : Good m p ≃ (Fin p → Column m) where
  toFun a r := ⟨split (encode off (m*p) a.val) r,(criterion m p hp a.val).mp a.property r⟩
  invFun data := ⟨decode off (m*p) (join (fun r => (data r).val)),by
    apply (criterion m p hp _).mpr
    rw [encode_decode,split_join]
    exact fun r => (data r).property⟩
  left_inv a := by
    apply Subtype.ext
    change decode off (m*p) (join (split (encode off (m*p) a.val)))=a.val
    rw [join_split,decode_encode]
  right_inv data := by
    funext r
    apply Subtype.ext
    change split (encode off (m*p) (decode off (m*p) (join (fun s => (data s).val)))) r=(data r).val
    rw [encode_decode,split_join]

/-- Each finite initial western row is counted once, including when
multiple forcing words would fail on the same initial row. -/
theorem exact_count (m p : Nat) (hp : 2≤p) : Nat.card (Good m p)=(2^m-1)^p := by
  classical
  have col : Fintype.card (Column m)=2^m-1 := by
    change Fintype.card {v : Fin m → Bool // ¬v=(fun _ => true)}=2^m-1
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [Nat.card_congr (phaseEquiv m p hp),Nat.card_eq_fintype_card,Fintype.card_fun,col,Fintype.card_fin]

#print axioms criterion
#print axioms physical_iff
#print axioms phaseEquiv
#print axioms exact_count
end W51.IsolatedOccupancy
