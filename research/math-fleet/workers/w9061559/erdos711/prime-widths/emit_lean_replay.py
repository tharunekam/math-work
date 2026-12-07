"""Emit a stock-Lean replay of one target cardinality, using the actual prime phases.

Modes 'kernel' and 'eval' produce, respectively, a theorem checked by the
Lean kernel and a compiled Boolean evaluation without a theorem.
"""
import argparse
import json
from pathlib import Path

def emit(certificate,target,mode):
    if certificate['width']!=111 or certificate['primes']!=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]:
        raise ValueError('Unexpected cutoffs')
    primes=certificate['primes']
    layers=certificate['layers'][target]
    if not (0<=target<=len(primes)) or len(layers)!=len(primes):
        raise ValueError('Bad target or number of layers')
    out=['prelude','import HallDag','import PrimeBitSlots','',
         f'namespace PrimeWidth.Replay{target}','open PrimeWidth.Hall PrimeWidth.BitSlots',
         'set_option maxRecDepth 180000','set_option maxHeartbeats 0',
         'set_option exponentiation.threshold 2500','']
    names=[]
    for stage,entries in enumerate(layers):
        cells=[int(x,16) for x in entries]
        parts=[]
        for j in range(0,len(cells),48):
            ns=f'part{stage}x{j//48}'
            parts.append(ns)
            body=', '.join(f'({x&31}, {x>>5})' for x in cells[j:j+48])
            out.append(f'private def {ns} : List (Nat × Nat) := [{body}]')
        name=f'layer{stage}'
        names.append(name)
        out.append(f'private def {name} : List (Nat × Nat) := '+(' ++ '.join(parts) if parts else '[]'))
    out+=['','private def primes : List Nat := ['+', '.join(map(str,primes))+']',
        'private def layers : List (List (Nat × Nat)) := ['+', '.join(names)+']',
        f'def test := verifyLayers (· ||| ·) (size 111) {target} (primes.map (allowed 111)) [({target},0)] layers']
    if mode=='kernel':
        out+=['theorem certified : test=true := by decide +kernel',
              f'theorem phase_bound : passes (· ||| ·) (size 111) {target} (primes.map (allowed 111)) {target} 0 = true :=',
              f'  verifyLayers_implies_passes _ _ _ _ _ _ certified ({target},0) (by simp)',
              '#print axioms phase_bound']
    else:
        out+=['#eval test']
    out+=['',f'end PrimeWidth.Replay{target}','']
    return '\n'.join(out)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('target',type=int)
    p.add_argument('mode',choices=['kernel','eval'])
    p.add_argument('output',type=Path)
    a=p.parse_args()
    a.output.write_text(emit(json.loads(a.certificate.read_text()),a.target,a.mode))
