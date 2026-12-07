import W51BilateralFiniteMap
import Ruliology.CellularAutomata.Rule30Realization

/-! A row returning between T and T+p is determined by its masked
center word through T+p-1. The ternary words at consecutive sites
form a bilateral trajectory of an explicit deterministic map.

Rui M. A. Dilão already gave the pure-period upper bound 3^p in
Complex Systems 3 (1989), p. 127. The three observer symbols are those
in the sponsor's Rule30SidewaysAttractors. This construction includes
all T transient time samples and reconstructs the entire physical row. -/
namespace W51.SponsorTemporalConfigurations

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30Jen (rule)
open W51.BilateralFiniteMap (Chain Cyclic local_cycle unique_chain spatial_period)

abbrev Word (n : Nat) := Fin n → Fin 3

def symbol (b e : Bool) : Fin 3 := if b then 2 else if e then 1 else 0

def active (d : Fin 3) : Bool := decide (d.val=2)
def view (d : Fin 3) : Bool := decide (d.val≠0)

private theorem active_symbol (b e : Bool) : active (symbol b e)=b := by
  cases b <;> cases e <;> rfl

def westDigit (now next : Fin 3) : Fin 3 := symbol (xor (active next) (view now)) (active now)

private theorem physical_digit (w c e ne : Bool) :
    westDigit (symbol c e) (symbol (rule w c e) ne)=symbol w c := by
  cases w <;> cases c <;> cases e <;> cases ne <;> rfl

def nextTime (T p : Nat) (positive : 0<p) (t : Fin (T+p)) : Fin (T+p) :=
  if h : t.val+1<T+p then ⟨t.val+1,h⟩ else ⟨T,by omega⟩

def turn (T p : Nat) (positive : 0<p) (v : Word (T+p)) : Word (T+p) :=
  fun t => westDigit (v t) (v (nextTime T p positive t))

def signature (x : Int → Bool) (n : Nat) (i : Int) : Word n :=
  fun t => symbol (evol x t.val i) (evol x t.val (i+1))

def Returns (x : Int → Bool) (T p : Nat) := evol x (T+p)=evol x T

private theorem next_sample {x : Int → Bool} {T p : Nat} (positive : 0<p) (back : Returns x T p)
    (t : Fin (T+p)) (i : Int) : evol x (nextTime T p positive t).val i=evol x (t.val+1) i := by
  unfold nextTime
  split
  · rfl
  · have last : t.val+1=T+p := by omega
    rw [last]
    exact (congrFun back i).symm

theorem signature_chain {x : Int → Bool} {T p : Nat} (positive : 0<p) (back : Returns x T p) :
    Chain (turn T p positive) (signature x (T+p)) := by
  intro i
  funext t
  change westDigit (symbol (evol x t.val (i+1)) (evol x t.val (i+1+1)))
    (symbol (evol x (nextTime T p positive t).val (i+1)) (evol x (nextTime T p positive t).val (i+1+1)))=_
  rw [next_sample positive back]
  change westDigit (symbol (evol x t.val (i+1)) (evol x t.val (i+1+1)))
    (symbol (rule (evol x t.val (i+1-1)) (evol x t.val (i+1)) (evol x t.val (i+1+1))) _)=_
  rw [physical_digit,show i+1-1=i by omega] <;> rfl

private def pack (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 3*pack v n+v n

private theorem pack_lt (v : Nat → Nat) (valid : ∀ t, v t<3) (n : Nat) : pack v n<3^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => have low := valid n; rw [pack,Nat.pow_succ]; omega

private theorem pack_eq {v w : Nat → Nat} (a : ∀ t,v t<3) (b : ∀ t,w t<3) :
    ∀ n, pack v n=pack w n → ∀ t, t<n → v t=w t
  | 0, _, _, small => by omega
  | n+1, eq, t, small => by
    have va := a n
    have vb := b n
    simp only [pack] at eq
    by_cases endpt : t=n
    · subst t; omega
    · exact pack_eq a b n (by omega) t (by omega)

private def digitAt {n : Nat} (v : Word n) (i : Nat) : Nat :=
  if h : i<n then (v ⟨i,h⟩).val else 0

private theorem digit_bound {n : Nat} (v : Word n) (i : Nat) : digitAt v i<3 := by
  unfold digitAt
  split
  · exact Fin.isLt _
  · decide

def code {n : Nat} (v : Word n) : Nat := pack (digitAt v) n

theorem code_lt {n : Nat} (v : Word n) : code v<3^n := pack_lt _ (digit_bound v) _

theorem code_injective {n : Nat} (v w : Word n) (eq : code v=code w) : v=w := by
  funext i
  apply Fin.ext
  have d := pack_eq (digit_bound v) (digit_bound w) n eq i.val i.isLt
  simpa only [digitAt,dite_eq_left i.isLt] using d

theorem bounded_spatial_period {x : Int → Bool} {T p : Nat} (positive : 0<p) (back : Returns x T p) :
    ∃ k : Nat, 0<k ∧ k≤3^(T+p) ∧ ∀ i : Int, x (i+k)=x i := by
  obtain ⟨k,pos,small,eq⟩ := spatial_period (signature_chain positive back) code _ code_lt code_injective
  refine ⟨k,pos,small,fun i => ?_⟩
  have first := congrArg active (congrFun (eq i) (⟨0,by omega⟩ : Fin (T+p)))
  simpa only [signature,active_symbol,evol] using first

/-- This numerical encoding at a single site is injective across all
returning whole-line rows and is bounded by 3^(T+p). -/
theorem code_determines_row {x y : Int → Bool} {T p : Nat} (positive : 0<p)
    (rx : Returns x T p) (ry : Returns y T p)
    (same : code (signature x (T+p) 0)=code (signature y (T+p) 0)) : x=y := by
  have cx := signature_chain positive rx
  have cy := signature_chain positive ry
  have all_cycles (z : Int → Bool) (rz : Returns z T p) (i : Int) :
      Cyclic (turn T p positive) (signature z (T+p) i) := by
    obtain ⟨k,pos,_,loop⟩ := local_cycle (signature_chain positive rz) code _ code_lt code_injective i
    exact ⟨k,pos,loop⟩
  have all := unique_chain cx cy (all_cycles x rx) (all_cycles y ry) (code_injective _ _ same)
  funext i
  have bit := congrArg active (congrFun (congrFun all i) (⟨0,by omega⟩ : Fin (T+p)))
  simpa only [signature,active_symbol,evol] using bit

#print axioms signature_chain
#print axioms code_lt
#print axioms code_injective
#print axioms bounded_spatial_period
#print axioms code_determines_row
end W51.SponsorTemporalConfigurations
