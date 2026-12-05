"""Build a standalone H4 proof whose hint search uses a small block-specific clause index."""
from pathlib import Path
import argparse,sys
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'lean'))
from assemble import read_certificate

def encode_pool(ids):
    """Store a strictly increasing set using Elias–Fano high and low parts."""
    ids = sorted(ids)
    width = max(0, ((ids[-1] + 1) // len(ids)).bit_length() - 1)
    low = sum((value % (1 << width)) << (width * i) for i, value in enumerate(ids))
    high = sum(1 << ((value >> width) + i) for i, value in enumerate(ids))
    return width, low, high


def once(text,old,new):
    if text.count(old)!=1:raise ValueError(old)
    return text.replace(old,new)

def build(certificate,output,receipt):
    variables,rows,hints=read_certificate(certificate)
    varcount=2*len(variables);n=len(rows)-len(hints);group=192
    # The numeric literal database is identical to the archived variable-guided
    # variant. Restore its original hint-search section before adding local pools.
    guided = (ROOT / 'alternatives/variable-guide/Candidate.lean').read_text()
    search = (ROOT / 'lean/HintSearch.lean.in').read_text()
    search = search.replace('ROWS', str(len(rows))).replace('LITERALS', str(varcount))
    s = guided[:guided.index('/-- A candidate clause occupies')] + search + '\n' + guided[guided.index('def rowOK ('):]
    assert sha256(s.encode()).hexdigest() == '8f564367d598e1a5ee150ed8bcd213303d8e2835f53ae92e36c484af55bfe4ad'
    groups = [set(j for hint in hints[i:i+group] for j in hint) for i in range(0, len(hints), group)]
    sizes = list(map(len, groups))
    packed = [encode_pool(pool) for pool in groups]
    blockrows=[f'({w},{hex(lo)},{hex(hi)})' for w,lo,hi in packed]
    decl='def poolCodes : Array (Nat × Nat × Nat) := #[\n  '+',\n  '.join(blockrows)+'\n]\n'
    decl+='''
/-- Elias–Fano lists are increasing. The high-bit positions store successive
high quotients offset by their ranks. The low bits are concatenated in rank order. -/
def growPool : Nat → Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, _, acc => acc
  | fuel+1, width, low, high, acc =>
    if high = 0 then acc else
    let smaller := high &&& (high - 1)
    let atBit := (high ^^^ smaller).log2
    let id := ((atBit - acc.size) <<< width) + (low % (1 <<< width))
    growPool fuel width (low >>> width) smaller (acc.push id)

def poolIds (g : Nat) : Array Nat :=
  let (w,low,high) := poolCodes.getD g (0,0,0)
  growPool POOLMAX w low high #[]

def lowerIndex (ids : Array Nat) (key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let m := (lo+hi)/2
      if ids.getD m 0 < key then lowerIndex ids key fuel (m+1) hi
      else lowerIndex ids key fuel lo m
    else lo

'''.replace('POOLMAX',str(max(sizes)))
    s=once(s,'def indexRow (m : Matrix) (j : Nat) : Matrix := Id.run do\n  let lits := db j',
            decl+'def indexRow (ids : Array Nat) (m : Matrix) (j : Nat) : Matrix := Id.run do\n  let lits := db (ids.getD j 0)')
    s=once(s,f'def matrix : Matrix := (List.range {len(rows)}).foldl indexRow',
         'def poolMatrix (ids : Array Nat) : Matrix := (List.range ids.size).foldl (indexRow ids)')
    s=once(s,'def exclude (st : SearchState)','def exclude (matrix : Matrix) (st : SearchState)')
    s=once(s,'def steps : Nat → SearchState → List Nat','def steps (ids : Array Nat) (matrix : Matrix) : Nat → SearchState → List Nat')
    s=once(s,'then [conflicts.log2] else','then [ids.getD conflicts.log2 0] else')
    s=once(s,'let j := oneOrZero.log2','let j := ids.getD oneOrZero.log2 0')
    s=once(s,'j :: steps fuel (exclude st (opp l))','j :: steps ids matrix fuel (exclude matrix st (opp l))')
    s=once(s,'  let seed : SearchState := ⟨(1 <<< i)-1','  let ids := poolIds ((i - '+str(n)+') / '+str(group)+')\n  let matrix := poolMatrix ids\n  let cutoff := lowerIndex ids i 16 0 ids.size\n  let seed : SearchState := ⟨(1 <<< cutoff)-1')
    s=once(s,f'  steps {varcount} ((db i).foldl exclude seed)',f'  steps ids matrix {varcount} ((db i).foldl (exclude matrix) seed)')
    # Give closed names to the two expensive structures shared by up to 192 proofs.
    # Every learned row in the block then unfolds literal closed constants.
    defs=[]
    for gi in range(len(groups)):
        defs.append(f'def localIds{gi} := poolIds {gi}\ndef localMatrix{gi} := poolMatrix localIds{gi}\n')
    defs.append('def localDB : Array (Array Nat × Matrix) := #['
                + ','.join(f'(localIds{gi},localMatrix{gi})' for gi in range(len(groups)))+']\n')
    s=once(s,'structure SearchState where',''.join(defs)+'\nstructure SearchState where')
    s=once(s,f'  let ids := poolIds ((i - {n}) / {group})\n  let matrix := poolMatrix ids',
           f'  let localPair := localDB.getD ((i - {n}) / {group}) (localIds0,localMatrix0)\n  let ids := localPair.1\n  let matrix := localPair.2')
    src=s.encode()
    if len(src)>524288:raise ValueError(('source length',len(src)))
    output.write_bytes(src)
    record={'proof_sha256':sha256(src).hexdigest(),'bytes':len(src),'mode':'local H4 RUP matrices',
            'learned':len(hints),'inputs':n,'clauses':len(rows),'group_size':group,
            'groups':len(groups),'max_local_clauses':max(sizes),'mean_local_clauses':sum(sizes)/len(sizes),
            'largest_global_matrix_bits':len(rows),'largest_local_matrix_bits':max(sizes),'kernel_checked':False}
    receipt.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['certificate','output','receipt']:p.add_argument(k,type=Path)
    a=p.parse_args();build(a.certificate,a.output,a.receipt)
