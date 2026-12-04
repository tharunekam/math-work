"""Assemble a direct numeric formula and constructor tree into the exact upstream proof."""
import argparse
from pathlib import Path
import sys
import re
import tempfile
from encode import inputs,emit_table

HERE=Path(__file__).resolve().parent
R=HERE.parent
sys.path[:0]=[str(R/'packed'),str(R/'literal')]
from submission_source import make, body, MOD, NAMESPACE
from build_trees import assemble

def make_direct(mode):
    reference=make(standalone=mode!='official',conditional=True)
    head=reference.split('namespace W40PackedBoard')[0]
    # The semantic lemmas for arbitrary input rules suffice for this direct certificate.
    head+='\n'+''.join(body(R/'packed'/(n+'.lean')) for n in ('PBoard','PRows','PCheck'))
    head+=body(HERE/'RangeCheck.lean')
    head+=body(R/'direct-input/DirectInput.lean').replace('Std.Sat.CNF','W40Certificate.CNF')
    head+=(R/'inferred/Geometry.lean.inc').read_text()
    rows,_=inputs()
    head+='\nnamespace W40Data\ndef get (t : Array (Array Nat)) (width i : Nat) : Nat :=\n  let pg := t[i/192]?.getD #[]\n  let block := pg[(i/12)%16]?.getD 0\n  (block >>> (width*(i%12))) &&& (2^width-1)\n'
    head+=emit_table('wires',[w for (_,_,w),_ in rows],48)+emit_table('cases',[m for _,m in rows],4)
    head+=f'def count := {len(rows)}\nend W40Data\n'
    source,counts,_,_=assemble(R/'rotated')
    head+='\n'.join(source.splitlines()[1:])+'\n'+(HERE/'DirectTail.lean.inc').read_text()
    if mode=='native':
        head+='''
def main (args : List String) : IO UInt32 := do
  let [n] := args | return 2
  let ok := match n.toNat? with
    | some 1 => W40DirectCase.runCase true true W40Literal.h1
    | some 2 => W40DirectCase.runCase true false W40Literal.h2
    | some 3 => W40DirectCase.runCase false true W40Literal.h3
    | some 4 => W40DirectCase.runCase false false W40Literal.h4
    | _ => false
  IO.println ok
  return if ok then 0 else 1
'''
        return head
    if mode=='conditional':
        start=reference.index('\nnamespace '+NAMESPACE+'\n')
        end=reference.index('\nend '+NAMESPACE,start)+len('\nend '+NAMESPACE)
        head+=reference[start:end]+'\n'
    conds=[f'W40DirectCase.runCase {a} {b} W40Literal.h{i} = true' for i,(a,b) in enumerate(
        [('true','true'),('true','false'),('false','true'),('false','false')],1)]
    if mode=='conditional':
        head+='theorem W40DirectCase.exactTarget '+''.join(f'(c{i} : {g}) ' for i,g in enumerate(conds,1))+f': {NAMESPACE}.H1 := W40DirectCase.complete c1 c2 c3 c4\n#print axioms W40DirectCase.exactTarget\n'
    else:
        for i,g in enumerate(conds,1):
            head+=f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 50000000 in\ntheorem W40DirectCase.c{i} : {g} := by decide +kernel\n'
        head+=f'\ntheorem OMA.solution : {NAMESPACE}.H1 := W40DirectCase.complete '+ ' '.join(f'W40DirectCase.c{i}' for i in range(1,5))+'\n'
    return head

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path)
    p.add_argument('--mode',choices=['official','conditional','native'],default='official')
    a=p.parse_args()
    src=make_direct(a.mode)
    a.file.write_text(src)
    print(len(src.encode()),a.file)
