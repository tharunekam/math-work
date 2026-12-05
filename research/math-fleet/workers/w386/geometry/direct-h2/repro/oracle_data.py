from pathlib import Path
import json
from h2_yes5 import Q
q=Q/'mask-geom-tables';out=Q/'kernel';out.mkdir(exist_ok=True)
(out/'H2Geom.lean').write_bytes((q/'Geometry.lean.part').read_bytes());rank=(q/'Learned.lean.part').read_text().split('private def learnedBlock0')[0]
text='import H2Geom\nnamespace H2Chart\n'+rank+''.join((q/(x+'.lean.part')).read_text()+'\n' for x in ['Delta2','Incidence','PriorDense','Buckets'])
text+="""
def phys (j : Nat) := (ranksRead (j >>> 5) >>> (12*(j &&& 31))) &&& 4095

def bitsFrom (map : Nat → Nat) (k : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => m
  | n+1, w, prev, m =>
    if w ≤ 1 then m else
      let a := (w ^^^ (w+1)).log2
      let y := w >>> (a+1)
      let next := prev+(a <<< k)+(y &&& ((1 <<< k)-1))
      bitsFrom map k n (y >>> k) next (m ||| (1 <<< map next))

def bits (map : Nat → Nat) (w : Nat) := bitsFrom map (w &&& 15) 2048 (w >>> 4) 0 0
def occurrence (j : Nat) := bits id (occRead j)

def deltaRow : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i =>
    let w := deltaRead i
    if w%2=0 then bits phys (w >>> 1) else
      let y := w >>> 1
      let digits := (y ^^^ (y+1)).log2+1
      let dist := (y >>> digits) &&& ((1 <<< (3*digits))-1)
      bits phys (y >>> (4*digits)) ^^^ deltaRow n (i-dist-1)
def row (i : Nat) := deltaRow 3 i

def parsePrior (i : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, left, w =>
    if left=0 then [] else
    if w%2=0 then
      ((w >>> 1) &&& 16383) :: parsePrior i n (left-15) (w >>> 15)
    else
      let y := w >>> 1
      let k := (y ^^^ (y+1)).log2
      let dist := (1 <<< k)+((y >>> (k+1)) &&& ((1 <<< k)-1))-1
      (i-dist-1) :: parsePrior i n (left-(2*k+2)) (w >>> (2*k+2))

def priors (i : Nat) : List Nat :=
  let p := i >>> 5
  let k := i &&& 31
  let z := priorIndexRead p
  let b := z &&& 15
  let idx := z >>> 4
  let mask := (1 <<< b)-1
  let a := (idx >>> (b*k)) &&& mask
  let e := (idx >>> (b*(k+1))) &&& mask
  parsePrior i 512 (e-a) (priorBitsRead p >>> a)
end H2Chart
"""
(out/'H2OracleData.lean').write_text(text)

