import Ruliology.CellularAutomata.Rule30Realization

/-! Two observed columns determine the western tip of their time triangle.
This is the masked reconstruction argument from @Hee-San's upstream
Rule 30 reduction R2, following Erica Jen's moving-edge argument.
Truncating a general initial row at the start of a white interval
makes the required observation length independent of the interval depth. -/

namespace W51.SponsorMaskedGap

open Ruliology.CellularAutomata
open Rule30Jen (rule)
open Rule30Realization (evol)
private theorem west_local (x y : Int → Bool) (t : Nat) (i : Int)
    (same : ∀ q, i-t≤q → x q=y q) : evol x t i=evol y t i := by
  induction t generalizing i with
  | zero => exact same i (by omega)
  | succ t ih =>
    simp only [evol]
    rw [ih (i-1) (fun q lo => same q (by omega)),ih i (fun q lo => same q (by omega)),
      ih (i+1) (fun q lo => same q (by omega))]

def mask (x : Int → Bool) (t : Nat) (i : Int) := evol x t i || evol x t (i+1)

private theorem previous (x : Int → Bool) (t : Nat) (i : Int) :
    evol x t (i-1)=xor (evol x (t+1) i) (mask x t i) := by
  change evol x t (i-1)=xor (rule (evol x t (i-1)) (evol x t i) (evol x t (i+1)))
    (evol x t i || evol x t (i+1))
  cases evol x t (i-1) <;> cases evol x t i <;> cases evol x t (i+1) <;> rfl

theorem tip (x : Int → Bool) (a b k : Nat) (i : Int)
    (center : ∀ j, j≤k → evol x (a+j) i=evol x (b+j) i)
    (masked : ∀ j, j<k → mask x (a+j) i=mask x (b+j) i) :
    evol x a (i-k)=evol x b (i-k) := by
  induction k generalizing i with
  | zero => simpa using center 0 (Nat.zero_le _)
  | succ k ih =>
    have left (j : Nat) (inside : j≤k) : evol x (a+j) (i-1)=evol x (b+j) (i-1) := by
      rw [previous,previous x (b+j),masked j (by omega)]
      exact congrArg (fun color => xor color (mask x (b+j) i))
        (by simpa only [Nat.add_assoc] using center (j+1) (by omega))
    rw [show i-(↑(k+1):Int)=i-1-k by omega]
    apply ih (i-1) left
    intro j inside
    unfold mask
    rw [left j (by omega),show i-1+1=i by omega,center j (by omega)]

private theorem moving (x : Int → Bool) (e : Int) (black : x e=true)
    (before : ∀ q, q<e → x q=false) (t : Nat) :
    evol x t (e-t)=true ∧ ∀ q, q<e-t → evol x t q=false := by
  induction t with
  | zero => exact ⟨by simpa [evol] using black,fun q h => before q (by simpa using h)⟩
  | succ t ih =>
    constructor
    · change rule (evol x t (e-↑(t+1)-1)) (evol x t (e-↑(t+1))) (evol x t (e-↑(t+1)+1))=true
      rw [ih.2 _ (by omega),ih.2 _ (by omega),show e-(↑(t+1):Int)+1=e-t by omega,ih.1]
      rfl
    · intro q h
      change rule (evol x t (q-1)) (evol x t q) (evol x t (q+1))=false
      rw [ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

private theorem westernmost (x : Int → Bool) (black : x 0=true) (d : Nat) :
    ∃ m, m≤d ∧ x (-(m:Int))=true ∧ ∀ j : Nat, m<j → j≤d → x (-(j:Int))=false := by
  induction d with
  | zero => exact ⟨0,Nat.le_refl _,black,fun _ a b => False.elim (by omega)⟩
  | succ d ih =>
    cases bit : x (-(↑(d+1):Int)) with
    | true => exact ⟨d+1,Nat.le_refl _,bit,fun _ a b => False.elim (by omega)⟩
    | false =>
      obtain ⟨m,small,on,off⟩ := ih
      refine ⟨m,by omega,on,fun j lo hi => ?_⟩
      by_cases last : j=d+1
      · simpa only [last] using bit
      · exact off j lo (by omega)

/-- If the center is initially black and both the center and its masked
eastern neighbor repeat on the indicated window, the next block of
2(T+p) western sites must contain a black site. Endpoints are included. -/
theorem masked_gap (x : Int → Bool) (d T p : Nat) (positive : 0<p) (black : x 0=true)
    (center : ∀ t, T≤t → t+p≤d+2*(T+p) → evol x (t+p) 0=evol x t 0)
    (masked : ∀ t, T≤t → t+p<d+2*(T+p) → mask x (t+p) 0=mask x t 0) :
    ∃ j : Nat, d<j ∧ j≤d+2*(T+p) ∧ x (-(j:Int))=true := by
  apply Classical.byContradiction
  intro absent
  let y : Int → Bool := fun q => if -(d:Int)≤q then x q else false
  obtain ⟨m,small,atEdge,off⟩ := westernmost x black d
  have edge : y (-(m:Int))=true := by simp [y,show -(d:Int)≤-(m:Int) by omega,atEdge]
  have before (q : Int) (west : q < -(m:Int)) : y q=false := by
    by_cases keep : -(d:Int)≤q
    · have eq : q=-(↑((-q).toNat):Int) := by omega
      rw [show y q=x q from ite_eq_left keep,eq]
      exact off _ (by omega) (by omega)
    · exact ite_eq_right keep
  have agreement (q : Int) (near : -(↑(d+2*(T+p)):Int)≤q) : y q=x q := by
    by_cases keep : -(d:Int)≤q
    · exact ite_eq_left keep
    · rw [show y q=false from ite_eq_right keep]
      cases color : x q with
      | false => rfl
      | true =>
        exact False.elim (absent ⟨(-q).toNat,by omega,by omega,by
          rwa [show -(↑((-q).toNat):Int)=q by omega]⟩)
  have copy (t : Nat) (inside : t≤d+2*(T+p)) (i : Int) (nonneg : 0≤i) :
      evol y t i=evol x t i := west_local y x t i (fun q lo => agreement q (by omega))
  have mcopy (t : Nat) (inside : t≤d+2*(T+p)) : mask y t 0=mask x t 0 := by
    unfold mask
    rw [copy t inside 0 (by decide),copy t inside (0+1) (by decide)]
  let k := m+T+p
  have same := tip y (T+p) T k 0 (by
    intro j within
    have endpt : T+p+j≤d+2*(T+p) := by dsimp [k] at within; omega
    rw [copy _ endpt 0 (by decide),copy (T+j) (by omega) 0 (by decide),
      show T+p+j=T+j+p by omega]
    exact center _ (by omega) (by omega)) (by
    intro j within
    have endpt : T+p+j<d+2*(T+p) := by dsimp [k] at within; omega
    rw [mcopy _ (by omega),mcopy (T+j) (by omega),show T+p+j=T+j+p by omega]
    exact masked _ (by omega) (by omega))
  have later := (moving y (-(m:Int)) edge before (T+p)).1
  have earlier := (moving y (-(m:Int)) edge before T).2 (0-(k:Int)) (by dsimp [k]; omega)
  rw [show -(m:Int)-(↑(T+p):Int)=0-(k:Int) by dsimp [k]; omega] at later
  rw [later,earlier] at same
  contradiction

#print axioms tip
#print axioms masked_gap
end W51.SponsorMaskedGap
