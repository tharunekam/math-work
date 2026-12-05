"""Integrate original W93/W40 geometric semantics with W134 trusted binary resolution."""
from pathlib import Path
import json
import re
import sys
from hashlib import sha256

def assemble(direct,base,parents,resolution,kernel):
    original=direct.read_text();data=parents.read_text()
    original=original.replace('This W140 proof uses the W93 replay and geometric bridge with a new trace.',
        "W93 supplies the geometric bridge. W140 reconstructs the new trace with W134's sound resolution calculus.")
    original=original.replace('The W93 H3 replay and adapter are reused with the H1 signs and independent trace.',
        "W93 supplies the geometric bridge. W126 replays the ordered H1 trace with W134's sound resolution calculus.")
    num=int(re.search(r'if j < (\d+) then \[\] else',data)[1])
    last=int(re.search(r'W93Rup.replay \(last := (\d+)\)',original)[1])
    cut=original.index('def Compatible (p : Nat → Prop)')
    before=original[:cut]+'end W93Rup\n\n'
    w134=resolution.read_text();w134=w134[w134.index('namespace W134Resolution'):w134.index('def lookup (count :')]
    # W134's resolution fold over an ordered chain; search only proposes row IDs.
    full=resolution.read_text()
    w134+=full[full.index('def collect (get :'):full.index('def build (count :')]
    w134+='def Good (v : Valuation) (cache : Array Clause) : Prop := ∀ c ∈ cache, Sat v c\n\nend W134Resolution\n'
    before+=w134+'\n'+kernel.read_text()+'\nnamespace W93Proof\n'
    before+=original[original.index('def opp (l :'):original.index('def lit0 :')]
    before+=base.read_text()+'\n'+data+'\n'
    before+=f'''def db (i : Nat) := baseList i
def source (i : Nat) := W134Resolution.encode (baseList i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem empty_certified : W140PureReplay.entry
    (W140PureReplay.build {num} source parents {last+1}) {last} = (0,0) := by decide +kernel

theorem unsat (v : W134Resolution.Valuation)
    (inputs : ∀ j, j < {num} → W93Rup.Satisfied (fun l => v (l / 2) = decide (l % 2 = 1)) (db j)) :
    False := by
  apply W140PureReplay.contradiction (v := v) (he := empty_certified)
  intro j hj
  obtain ⟨l,hm,hv⟩ := inputs j hj
  exact W134Resolution.encode_sat v hm hv

end W93Proof
'''
    suffix=original[original.index('namespace W93Geom'):]
    old='apply W93Proof.unsat (model h) (opposite h)'
    if suffix.count(old)!=1:raise ValueError('Unexpected geometric unsat bridge')
    suffix=suffix.replace(old,'apply W93Proof.unsat (fun i => atomValue h (atom i))')
    return before+suffix
if __name__=='__main__':
    # DIRECT BASE PARENTS W134RESOLUTION KERNEL OUTPUT
    d,b,p,w,k,out=map(Path,sys.argv[1:])
    source=assemble(d,b,p,w,k);out.write_text(source)
    print(json.dumps(dict(bytes=out.stat().st_size,sha256=sha256(out.read_bytes()).hexdigest()),indent=2))
