"""Write a check using the actual initial and final reflected-pair assumptions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['seeds','trees','out']:parser.add_argument(name,type=Path)
    args=parser.parse_args()
    expected=json.loads((Path(__file__).resolve().parent.parent/'all.json').read_bytes())
    for p in [args.seeds,args.trees]:
        assert sha256(p.read_bytes()).hexdigest()==expected['inputs'][p.name]
    seeds=args.seeds.read_text().splitlines();trees=args.trees.read_text().splitlines()
    chosen={0,1,2,len(trees)-3,len(trees)-2,len(trees)-1}
    intervals=[];expected_at={};start=0
    for i,(seed,tree) in enumerate(zip(seeds,trees,strict=True)):
        s=seed.split();t=tree.split();assert s[:2]==t[:2]
        width=t[4:].count('0')
        if i in chosen:
            keys=[2*(abs(l)-1)+int(l>0) for l in map(int,s[2:])]
            intervals.append((start,width,keys))
            for k in keys:expected_at.setdefault(k,[]).append((start,width))
        start+=width
    assert len(seeds)==1899 and start==17329
    src=['import MaskTrie','namespace W40ActualTrieSeeds','open W40MaskTrie',
         'def bits (start width : Nat) := (2^width-1) <<< start',
         'def plant (t : Trie) (start width : Nat) (keys : List Nat) :=',
         '  keys.foldl (fun tree k => add tree k (bits start width)) t']
    for j,(first,width,keys) in enumerate(intervals):
        src.append(f'def board{j} := plant '+('.empty' if not j else f'board{j-1}')+f' {first} {width} '+str(keys))
    final=f'board{len(intervals)-1}'
    checks=[]
    for k in sorted(set(expected_at)|{2079}):
        runs=expected_at.get(k,[])
        rhs=' ||| '.join(f'bits {a} {b}' for a,b in runs) if runs else '0'
        checks.append(f'(get {final} {k} == ({rhs}))')
    src+=['def correct := '+' &&\n  '.join(checks),'set_option maxRecDepth 100000 in',
          'set_option maxHeartbeats 3000000 in','theorem actual_seed_columns : correct = true := by decide +kernel',
          'end W40ActualTrieSeeds','#print axioms W40ActualTrieSeeds.actual_seed_columns']
    args.out.write_text('\n'.join(src)+'\n')
    print(json.dumps({'input_worlds':start,'real_regions':len(intervals),'updates':sum(len(x[2]) for x in intervals),
                      'exact_columns_checked':len(checks),'intervals':[(s,n) for s,n,_ in intervals]}))


if __name__=='__main__':main()
