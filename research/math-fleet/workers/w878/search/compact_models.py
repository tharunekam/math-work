"""Encode each checked pair of permutations by two exact mixed-radix ranks."""
import json
import re
from pathlib import Path
from build_program import DIR,table,MOD

FUN='''
private def unpackRank : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel+1, rank, pool =>
    let i := rank % (fuel+1)
    pool[i]?.getD 0 :: unpackRank fuel (rank / (fuel+1)) (pool.eraseIdx i)

private def rankedMap (xs : List Nat) (i : Lab) : Lab := Fin.ofNat 35 (xs[i.val]?.getD 0)
private def rankedInverse (xs : List Nat) (i : Lab) : Lab := Fin.ofNat 35 (xs.idxOf i.val)

private def rankedWitness (t : Fin 3) (flip : Bool) (p l : Nat) : ModelWitness :=
  let xs := unpackRank 35 p (List.range 35)
  let ys := unpackRank 35 l (List.range 35)
  ⟨t, flip, rankedMap xs, rankedInverse xs, rankedMap ys, rankedInverse ys⟩
'''

def rank(values):
    pool=list(range(len(values)));digits=[]
    for v in values:
        i=pool.index(v);digits.append((len(pool),i));pool.pop(i)
    n=0
    for radix,i in reversed(digits):n=n*radix+i
    pool=list(range(len(values)));check=n;xs=[]
    while pool:
        check,i=divmod(check,len(pool));xs.append(pool.pop(i))
    if xs!=values or check:raise ValueError('bad rank')
    return n

def replace(text,table):
    count=0
    def convert(m):
        nonlocal count
        key=int(m[1]);_,w=table[key];count+=1
        return f'  | {key} => rankedWitness {w["t"]} {str(w["flip"]).lower()} {hex(rank(w["p"]))} {hex(rank(w["l"]))}'
    text,n=re.subn(r'^  \| (\d+) => indexedWitness [0-2] (?:true|false)(?: 0x[\da-f]+){4}$',convert,text,flags=re.M)
    if len(table)!=n:raise ValueError(f'unexpected model count {len(table)} {n}')
    # Place the definitions in Cage70.Checker before every witness-table branch.
    start=re.search(r'^(?:private def witnessBucket0|def alg\d+Witness \(state)',text,flags=re.M)
    if not start:raise ValueError('table prefix missing')
    return text[:start.start()]+FUN+'\n'+text[start.start():]

if __name__=='__main__':
    cases=json.loads((DIR/'sym-enumeration.json').read_text())['cases'];all_w={}
    for c in cases:all_w.update(table(c['mask']))
    p=DIR/'AllPrograms.lean';out=DIR/'AllProgramsRanked.lean'
    out.write_text(replace(p.read_text(),all_w))
    probe=DIR/'ProbeMixed4458.lean';test=DIR/'ProbeMixedRanked4458.lean'
    test.write_text(replace(probe.read_text(),table(4458)))
    print(json.dumps({'old_bytes':p.stat().st_size,'new_bytes':out.stat().st_size,
                      'unique_states':len(all_w),'max_rank_bits':max(rank(w['p']).bit_length() for _,w in all_w.values())}))
