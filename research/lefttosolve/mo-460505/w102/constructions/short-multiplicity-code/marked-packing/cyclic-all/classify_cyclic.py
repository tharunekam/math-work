"""Enumerate regular C32 linear packings and exhibit each geometric exclusion."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import subprocess

here = Path(__file__).resolve().parent
N = 32
SHORT = (0, 8, 16, 24)

def translate(block, shift):
    return tuple(sorted((x + shift) % N for x in block))

def normalize(block):
    return min(translate(block, -x) for x in block)

def act(pair, unit):
    return tuple(sorted(normalize([(unit*x)%N for x in b]) for b in pair))

def orbit_pairs():
    bases=[]
    for tail in combinations(range(1, N), 3):
        b = (0, *tail)
        if b != normalize(b):continue
        d = {min(y-x, N-y+x) for x,y in combinations(b,2)}
        if len(d)==6 and d.isdisjoint({8,16}):bases.append((b,d))
    pairs={(a,b) for i,(a,d) in enumerate(bases) for b,e in bases[i+1:] if not (d&e)}
    return len(bases),pairs

def planes(pair):
    return sorted({translate(base,t) for base in (SHORT,*pair) for t in range(N)})

def replay_seed(pair, seed):
    blocks=planes(pair)
    reached=set(seed)
    steps=[]
    while True:
        before=len(reached)
        for i,block in enumerate(blocks):
            missing=set(block)-reached
            if len(missing)==1:
                z=missing.pop();steps.append((i,z));reached.add(z)
        if len(reached)==before:break
    return {'seed':sorted(seed),'steps':steps,'closure_size':len(reached),
            'whole_blocks':sum(set(b)<=reached for b in blocks)}

def main():
    nb,pending=orbit_pairs()
    classes=[]
    while pending:
        pair=min(pending)
        images={act(pair,u):u for u in range(1,N,2)}
        assert set(images)<=pending
        pending-=set(images)
        classes.append((pair,images))
    inputs=''.join(' '.join(str(sum(1<<x for x in b)) for b in planes(p))+'\n' for p,_ in classes)
    with TemporaryDirectory() as scratch:
        exe=Path(scratch)/'find'
        subprocess.run(['c++','-O3','-std=c++20',str(here/'find_seeds.cpp'),'-o',str(exe)],check=True)
        proc=subprocess.run([str(exe)],input=inputs,text=True,check=True,capture_output=True)
    result=[]
    roster=[]
    for ci,((rep,images),line) in enumerate(zip(classes,proc.stdout.splitlines(),strict=True)):
        seedmask,end,best=map(int,line.split())
        seed=[i for i in range(N) if (seedmask>>i)&1]
        representative=replay_seed(rep,seed)
        assert representative['closure_size']==end.bit_count() and representative['whole_blocks']==best
        result.append({'id':ci,'full_bases':rep,'six_seed_max_blocks':best,'sample':representative,
                       'unit_orbit_size':len(images)})
        for image,u in sorted(images.items()):
            proof=replay_seed(image,[(u*x)%N for x in seed])
            assert proof['whole_blocks']==best
            roster.append({'full_bases':image,'class_id':ci,'multiplier':u,'span':proof})
    evidence={'N':N,'forced_short_orbit_base':SHORT,'full_bases_eligible_with_short_orbit':nb,
              'block_indexing':'lexicographic, zero-based, after sorting all translates of the three bases',
              'step_schema':'[complete block index, newly derived label]',
              'classes':result,'packings':sorted(roster,key=lambda r:r['full_bases'])}
    target=here/'regular-cyclic-32-certificates.json'
    target.write_text(json.dumps(evidence,separators=(',',':'))+'\n')
    print('Classes, abstract labelled packings, cap counts:',len(result),len(roster),
          sorted(Counter(r['span']['whole_blocks'] for r in roster).items()))
    print('SHA-256',hashlib.sha256(target.read_bytes()).hexdigest())
if __name__=='__main__':main()
