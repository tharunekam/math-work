/- SPDX-License-Identifier: Apache-2.0
Finite-state certification of arbitrary concatenations and repetitions of
mask instructions, lifted to standing turns on the actual natural clocks.
-/
import W19MaskWord
namespace W19ClockWordPhases
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord
open W19ClockTraps (Owner Clocks advance bit)
open W19ExactBoard (leftNow)

structure Parity where
  ab : Bool
  ac : Bool
  bc : Bool
  deriving DecidableEq

def parity (n : Clocks) : Parity := ⟨leftNow n.ab,leftNow n.ac,leftNow n.bc⟩

def available (p : Parity) : Owner → Bool
  | .a => p.ab && p.ac
  | .b => !p.ab && p.bc
  | .c => !p.ac && !p.bc

def toggle (b read : Bool) := if read then !b else b

def step (p : Parity) (o : Owner) (r : HeaderReader) : Parity :=
  match o with
  | .a => ⟨toggle p.ab (r.reads false),toggle p.ac (r.reads true),p.bc⟩
  | .b => ⟨toggle p.ab (r.reads false),p.ac,toggle p.bc (r.reads true)⟩
  | .c => ⟨p.ab,toggle p.ac (r.reads false),toggle p.bc (r.reads true)⟩

private theorem toggleBit (n : ℕ) (b : Bool) : leftNow (n+bit b)=toggle (leftNow n) b := by
  cases b with
  | false => simp [toggle,bit]
  | true =>
    by_cases e : n%2=0
    · have h : (n+1)%2≠0 := by omega
      simp [leftNow,toggle,bit,e,h]
    · have h : (n+1)%2=0 := by omega
      simp [leftNow,toggle,bit,e,h]

private theorem stepParity (n : Clocks) (o : Owner) (r : HeaderReader) :
    parity (counted n o r)=step (parity n) o r := by
  cases o <;> simp [counted,advance,step,parity,toggleBit]

def run (p : Parity) : List Key → Option Parity
  | [] => some p
  | (o,r)::ks => if available p o then run (step p o r) ks else none

theorem append {p q : Parity} {a : List Key} (ok : run p a=some q) (b : List Key) :
    run p (a++b)=run q b := by
  induction a generalizing p with
  | nil => simpa [run] using congrArg (fun z => z.bind (fun u => run u b)) ok
  | cons k a ih =>
    obtain ⟨o,r⟩ := k
    cases e : available p o with
    | false => simp [run,e] at ok
    | true => simp [run,e] at ok ⊢;exact ih ok

def repeatWord (ks : List Key) : ℕ → List Key
  | 0 => []
  | n+1 => ks++repeatWord ks n

theorem repetitions {p : Parity} {ks : List Key} (ok : run p ks=some p) (n : ℕ) :
    run p (repeatWord ks n)=some p := by
  induction n with
  | zero => rfl
  | succ n ih => exact (append ok _).trans ih

theorem turns {n : Clocks} {ks : List Key} {p : Parity} (ok : run (parity n) ks=some p)
    (ac : p.ac=false) (bc : p.bc=false) : Turns n ks := by
  induction ks generalizing n with
  | nil =>
    have eq := Option.some.inj ok
    exact ⟨(congrArg Parity.ac eq).trans ac,(congrArg Parity.bc eq).trans bc⟩
  | cons k ks ih =>
    obtain ⟨o,r⟩ := k
    cases e : available (parity n) o with
    | false => simp [run,e] at ok
    | true =>
      refine ⟨?_,ih ?_⟩
      · cases o <;> simpa [turn,parity,available] using e
      · rw [stepParity];simpa [run,e] using ok

theorem masksAppend (o : Owner) (a b : List Key) : masks o (a++b)=masks o a++masks o b := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    obtain ⟨p,r⟩ := k
    by_cases eq : p=o <;> simp [masks,eq,ih]

theorem repeatEmpty (o : Owner) (ks : List Key) (empty : masks o ks=[]) (n : ℕ) :
    masks o (repeatWord ks n)=[] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord,masksAppend,empty,ih]

theorem repeatOne (o : Owner) (ks : List Key) (r : HeaderReader) (one : masks o ks=[r]) (n : ℕ) :
    masks o (repeatWord ks n)=List.replicate n r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord,masksAppend,one,ih,List.replicate_succ]
end W19ClockWordPhases
