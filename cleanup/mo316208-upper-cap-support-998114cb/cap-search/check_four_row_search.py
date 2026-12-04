"""Compare the integer pair-sum row catalogue with brute-force exact rational sums."""
import hashlib,itertools,json,random
from fractions import Fraction
from pathlib import Path
import four_row_search as f

def check():
    rng=random.Random(316208);tested=0
    for S in (39,40,47,48,63,64,79,80):
        for _ in range(6):
            es=[(a,S-a) for a in range(S+1) if a!=S-a and (S%2==0 or a%2==0)]
            rng.shuffle(es);es=es[:15];comp={a:a for e in es for a in e}
            direct={tuple(sorted(row)) for _,row in f.neutral_rows(es,comp,90)};brute=set()
            for n in ([4] if S%2 else [3,4]):
                for m in itertools.combinations(es,n):
                    tested+=1
                    if len({abs(b-a) for a,b in m})==n and sum(Fraction(1,b-a) for a,b in m)==0 and f.compatible_with_chains(m,comp):brute.add(tuple(sorted(m)))
            assert direct==brute
    here=Path(__file__).resolve().parent
    p=here/'four-row-results/C90-original-s0-z10-build.receipt.json';m=json.loads(p.read_text())
    return {'domains':48,'raw_subsets_vs_fraction':tested,'source_sha256':hashlib.sha256((here/'four_row_search.py').read_bytes()).hexdigest(),'build_receipt_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'C90_build':{k:m[k] for k in ['status','rows_by_kind','free_slots','variables','constraints','model_proto_sha256']},'no_physical_solve_in_control':True}

if __name__=='__main__':print(json.dumps(check(),indent=2))
