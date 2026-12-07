import W51IsolatedOccupancy
import W51OriginalR2

namespace W51.CanonicalOccupancy
open W51.AllIsolatedPhases (Hits Clears Isolated)
open W51.ForcedPrefixes (pad prefix_local)
open W51.ForcedHalf (simulate simulate_evolves)
open W51.SevenHistory (pack packed_value packed_bound)
open OMA.R_Rule30_centerColumn_not_eventually_periodic_R2 (H2)

def Exhausts : Prop := ∀ u : Nat → Bool, (∃ K,∀ j,K≤j → u j=false) →
  ∀ p,2≤p → ∃ m,Clears p (m*p) (pad (fun j : Fin (m*p) => u j.val))

private def word (p z t : Nat) := z.testBit (t%p)

private theorem encoding (w : Nat → Bool) (p : Nat) (hp : 0<p) (clock : ∀ t,w (t+p)=w t) :
    ∃ z : Fin (2^p), word p z.val=w := by
  refine ⟨⟨pack w p 0,packed_bound _ _ _⟩,?_⟩
  funext t
  have iter (k : Nat) : w (t%p+p*k)=w (t%p) := by
    induction k with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,clock,ih]
  change (pack w p 0).testBit (t%p)=w t
  rw [packed_value _ _ _ _ (Nat.mod_lt _ hp),Nat.zero_add]
  simpa only [Nat.mod_add_div] using (iter (t/p)).symm

/-- Exactly Hee-San's original H2 is exhaustion of each finite western
row by the jointly counted finite-horizon sets, separately for every period. -/
theorem original_iff : H2 ↔ Exhausts := by
  classical
  constructor
  · intro h2 u finite p hp
    have one (z : Fin (2^p)) : ∃ t,
        (∃ i,word p z.val i=true) → Isolated (word p z.val) → Hits (word p z.val) u t := by
      let w := word p z.val
      by_cases active : (∃ i,w i=true) ∧ Isolated w
      · have clock (t : Nat) : w (t+p)=w t := by simp only [w,word,Nat.add_mod_right]
        have ev := simulate_evolves w u
        obtain ⟨t,on,hit⟩ := h2 w (simulate w u) p (by omega) clock active.1 active.2 finite ev.1 ev.2
        exact ⟨t+1,fun _ _ => ⟨t,by omega,on,hit⟩⟩
      · exact ⟨0,fun nonempty iso => False.elim (active ⟨nonempty,iso⟩)⟩
    choose age legal using one
    let m := Finset.univ.sup age+1
    refine ⟨m,?_⟩
    intro w clock nonempty iso
    obtain ⟨z,eq⟩ := encoding w p (by omega) clock
    have yes := legal z (by rwa [eq]) (by rwa [eq])
    rw [eq] at yes
    obtain ⟨t,ht,on,hit⟩ := yes
    have maxAge : age z≤Finset.univ.sup age := Finset.le_sup (Finset.mem_univ z)
    have mult : m≤m*p := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1≤p by omega)
    have before : t<m := by dsimp [m]; omega
    have inside : t<m*p := Nat.lt_of_lt_of_le before mult
    let a : Fin (m*p) → Bool := fun j => u j.val
    have same := prefix_local (simulate_evolves w (pad a)) (simulate_evolves w u) (m*p)
      (fun j hj => by change pad a j=u j; exact dif_pos hj) t 0 (by omega)
    exact ⟨t,inside,on,same.trans hit⟩
  · intro exhaust w X p positive clock nonempty iso finite wall inner
    by_cases one : p=1
    · subst p
      obtain ⟨t,on⟩ := nonempty
      have blank := iso t on
      rw [clock t,on] at blank <;> contradiction
    · have hp : 2≤p := by omega
      obtain ⟨m,clear⟩ := exhaust (X 0) finite p hp
      let a : Fin (m*p) → Bool := fun j => X 0 j.val
      obtain ⟨t,_ht,on,hit⟩ := (W51.IsolatedOccupancy.physical_iff m p a).mp clear
        w X clock nonempty iso finite wall inner (fun _ => rfl)
      exact ⟨t,on,hit⟩

theorem monotone_window (u : Nat → Bool) (p m n : Nat) (le : m≤n)
    (clear : Clears p (m*p) (pad (fun j : Fin (m*p) => u j.val))) :
    Clears p (n*p) (pad (fun j : Fin (n*p) => u j.val)) := by
  let a : Fin (m*p) → Bool := fun j => u j.val
  let b : Fin (n*p) → Bool := fun j => u j.val
  have span : m*p≤n*p := Nat.mul_le_mul_right p le
  intro w clock black iso
  obtain ⟨t,ht,on,hit⟩ := clear w clock black iso
  have init (j : Nat) (hj : j<m*p) : simulate w (pad b) 0 j=simulate w (pad a) 0 j := by
    have newer : j<n*p := by omega
    simp only [simulate,pad,dif_pos newer,dif_pos hj,a,b]
  have same := prefix_local (simulate_evolves w (pad b)) (simulate_evolves w (pad a))
    (m*p) init t 0 (by omega)
  exact ⟨t,by omega,on,same.trans hit⟩

#print axioms monotone_window
#print axioms original_iff
end W51.CanonicalOccupancy
