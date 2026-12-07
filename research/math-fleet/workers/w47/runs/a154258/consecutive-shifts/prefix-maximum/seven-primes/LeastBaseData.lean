module
prelude
public import ShortPrime
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.LeastBases
open SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.ConsecutiveShifts.ShortPrime

def sieve (ds : List Nat) (a : Nat) : Bool :=
  [2,3,5,7].all (fun q => ds.all (fun d => (a+d)%q != 0))

theorem sieve_of_primes (ds : List Nat) (b : Nat) (hb : 7<b)
    (each : ∀ d ∈ ds, OddPrime (b+d)) : sieve ds (b%210) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply List.all_eq_true.mpr
  intro d hd
  have checked : [2,3,5,7].all (fun n : Nat => decide (2≤n ∧ n≤7 ∧ n∣210)) = true := by decide +kernel
  obtain ⟨lo,hi,div⟩ := of_decide_eq_true (List.all_eq_true.mp checked q hq)
  have align : (b+d)%q = ((b%210)+d)%q := by
    rw [Nat.add_mod b d,Nat.add_mod (b%210) d,Nat.mod_mod_of_dvd b div]
  apply bne_iff_ne.mpr
  intro zero
  exact (each d hd).2.2 q lo (by omega) (align.trans zero)

structure Exclusion where
  candidate : Nat
  offset : Nat
  divisor : Nat

def Exclusion.valid (ds : List Nat) (v : Exclusion) : Bool :=
  decide (v.offset ∈ ds) && 2≤v.divisor && v.divisor<v.candidate+v.offset &&
    (v.candidate+v.offset)%v.divisor == 0

structure Report where
  sampleIndex : Fin 3
  residues : List Nat
  exclusions : List Exclusion

def Report.sample (r : Report) : Example := examples.get r.sampleIndex

def reports : List Report := [
  ⟨0,[11,131],[]⟩,
  ⟨1,[167],[
    ⟨167,80,13⟩,⟨377,0,13⟩,⟨587,80,23⟩,⟨797,6,11⟩,⟨1007,0,19⟩,
    ⟨1217,44,13⟩,⟨1427,80,11⟩,⟨1637,6,31⟩,⟨1847,6,17⟩,⟨2057,0,11⟩,
    ⟨2267,12,43⟩,⟨2477,6,13⟩,⟨2687,60,41⟩,⟨2897,32,29⟩,⟨3107,0,13⟩,
    ⟨3317,0,31⟩,⟨3527,60,17⟩,⟨3737,0,37⟩,⟨3947,6,59⟩,⟨4157,6,23⟩,
    ⟨4367,0,11⟩,⟨4577,0,23⟩,⟨4787,32,61⟩,⟨4997,0,19⟩,⟨5207,0,41⟩,
    ⟨5417,6,11⟩,⟨5627,0,17⟩,⟨5837,0,13⟩,⟨6047,12,73⟩,⟨6257,32,19⟩,
    ⟨6467,0,29⟩,⟨6677,0,11⟩,⟨6887,0,71⟩,⟨7097,0,47⟩,⟨7307,6,71⟩,
    ⟨7517,80,71⟩,⟨7727,6,11⟩,⟨7937,6,13⟩,⟨8147,6,31⟩,⟨8357,0,61⟩,
    ⟨8567,0,13⟩,⟨8777,0,67⟩,⟨8987,0,11⟩,⟨9197,0,17⟩,⟨9407,0,23⟩,
    ⟨9617,0,59⟩,⟨9827,0,31⟩,⟨10037,6,11⟩,⟨10247,32,19⟩,⟨10457,12,19⟩,
    ⟨10667,6,13⟩,⟨10877,0,73⟩,⟨11087,12,11⟩,⟨11297,0,11⟩,⟨11507,0,37⟩,
    ⟨11717,6,19⟩]⟩,
  ⟨2,[97,187],[
    ⟨97,46,11⟩,⟨187,0,11⟩,⟨307,12,11⟩,⟨397,6,13⟩,⟨517,0,11⟩,
    ⟨607,96,19⟩,⟨727,52,19⟩,⟨817,0,19⟩,⟨937,6,23⟩,⟨1027,0,13⟩,
    ⟨1147,0,31⟩,⟨1237,6,11⟩,⟨1357,0,23⟩]⟩
]

def Report.valid (r : Report) : Bool :=
  (List.range 210).all (fun a => sieve r.sample.offsets a == decide (a ∈ r.residues)) &&
  (List.range 8).all (fun b => r.sample.offsets.any (fun d => !primeCheck (b+d))) &&
  r.exclusions.all (Exclusion.valid r.sample.offsets) &&
  r.residues.all (fun a => (List.range (r.sample.base/210+1)).all (fun k =>
    r.sample.base ≤ 210*k+a || r.exclusions.any (fun v => v.candidate == 210*k+a)))

#print axioms sieve_of_primes
end SunA154258.ConsecutiveShifts.LeastBases
