prelude
import Flux16
import SeedFluxBasics

namespace Rule30PhysicalBasis

open Rule30LeftSeed (run from_return)
open Rule30SeedFlux (bit bit_row)
open Rule30Flux16 (mask coeff)
open Rule30PairFlux (pair)

def offset : Nat → Nat
  | 0 => 0
  | 1 => 8
  | 2 => 29
  | 3 => 31
  | 4 => 400
  | 5 => 402
  | 6 => 403
  | 7 => 405
  | _ => 0

def first : Nat → Nat
  | 0 => 65535
  | 1 => 13107
  | 2 => 19275
  | 3 => 26985
  | 4 => 40800
  | 5 => 49470
  | 6 => 21634
  | 7 => 22258
  | _ => 0

def second : Nat → Nat
  | 0 => 65535
  | 1 => 65535
  | 2 => 65535
  | 3 => 9509
  | 4 => 65535
  | 5 => 21634
  | 6 => 31019
  | 7 => 19890
  | _ => 0

def code : Nat → Nat
  | 0 => 255
  | 1 => 85
  | 2 => 204
  | 3 => 119
  | 4 => 210
  | 5 => 242
  | 6 => 48
  | 7 => 37
  | _ => 0

def inverseUnit : Nat → Nat
  | 0 => 127
  | 1 => 58
  | 2 => 207
  | 3 => 145
  | 4 => 112
  | 5 => 48
  | 6 => 194
  | 7 => 152
  | _ => 0


/-- XOR of exactly the selected entries among the first n. -/
def pick (entry : Nat → Nat) (selection : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pick entry selection n ^^^ (if selection.testBit n then entry n else 0)

theorem all_bytes : ∀ b : Fin 256, pick code (pick inverseUnit b.val 8) 8=b.val := by decide +kernel

private theorem ct : ∀ a t s : Fin 16, coeff a.val (t.val+8) s.val=coeff a.val t.val s.val := by
  decide +kernel

theorem coeff_period (a t s : Nat) : coeff a (t+8) s=coeff a t s := by
  let norm (n : Nat) : Fin 16:=⟨n%16,Nat.mod_lt _ (by decide)⟩
  have h:=ct (norm a) (norm t) (norm s)
  simpa only [norm,coeff,Rule30Flux16.coord,Nat.mod_mod,Nat.mod_add_mod] using h

/-- Every 16-phase Green mask, on an arbitrary source, has only eight phase coordinates. -/
theorem mask_period (a : Nat) (w : Nat → Bool) (t : Nat) : mask a w (t+8)=mask a w t :=
  congrArg (fun f : Nat → Bool => Rule30Flux16.sum f 16)
    (funext fun s=>congrArg (fun b=>w (s%16) && b) (coeff_period a t s))

def returning : Nat := 0x230107846df4723cc3a698751fb4d687c0e90779a7a005edf5e59b96b6e18540554155409e2ebe6d6c6d0b16c706606c34737b

set_option maxRecDepth 5000 in
private theorem reached : run 407 1 505=returning := by decide +kernel

private theorem loop : run 407 returning 16=returning := by decide +kernel

def word (w s : Nat) := w.testBit (s%16)

private theorem rows : ∀ i : Fin 8, ∀ q : Fin 16,
    (run 407 returning q.val).testBit (offset i.val)=word (first i.val) (505+q.val) ∧
    (run 407 returning q.val).testBit (offset i.val+1)=word (second i.val) (505+q.val) := by
  decide +kernel

private theorem small : ∀ i : Fin 8, offset i.val+1<407 := by decide +kernel

private theorem read_at (j w : Nat) (hj : j<407)
    (sample : ∀ q : Fin 16, (run 407 returning q.val).testBit j=word w (505+q.val)) (n : Nat) :
    bit 1 (505+n) j=word w (505+n) := by
  rw [bit_row 407 1 505 returning n reached _ (by omega)]
  have readn (r : Nat) : Rule30Packed.read r (j:Int)=r.testBit j := by simp [Rule30Packed.read]
  rw [readn,←from_return 407 returning 16 loop n]
  have e:=sample ⟨n%16,Nat.mod_lt _ (by decide)⟩
  exact e.trans (congrArg (Nat.testBit w) (show (505+n%16)%16=(505+n)%16 by omega))

/-- At every age beginning at 505, all sixteen cells used for the eight pair words
are the displayed diagonal cells of the unbounded single-seed orbit. -/
theorem actual (i : Fin 8) (n : Nat) :
    bit 1 (505+n) (offset i.val)=word (first i.val) (505+n) ∧
    bit 1 (505+n) ((offset i.val+1:Nat):Int)=word (second i.val) (505+n) := by
  have hi:=small i
  exact ⟨read_at _ _ (by omega) (fun q=>(rows i q).1) n,
    read_at _ _ hi (fun q=>(rows i q).2) n⟩

private theorem output_table : ∀ i : Fin 8, ∀ t : Fin 16,
    mask (1+offset i.val) (pair (word (first i.val)) (word (second i.val))) t.val=
      (code i.val).testBit (t.val%8) := by decide +kernel

/-- Eight fixed genuine adjacent-pair sources give the eight basis codewords. -/
theorem outputs (i : Fin 8) (t : Nat) :
    mask (1+offset i.val) (pair (word (first i.val)) (word (second i.val))) t=
      (code i.val).testBit (t%8) := by
  have h:=output_table i ⟨t%16,Nat.mod_lt _ (by decide)⟩
  simpa only [mask,coeff,Rule30Flux16.coord,Nat.mod_mod,show (t%16)%8=t%8 by omega] using h

end Rule30PhysicalBasis
#print axioms Rule30PhysicalBasis.mask_period
#print axioms Rule30PhysicalBasis.all_bytes
#print axioms Rule30PhysicalBasis.actual
#print axioms Rule30PhysicalBasis.outputs
