"""Check the rank table by independent subset maximization and run exact signed controls."""
from itertools import combinations
from pathlib import Path
import hashlib,json,random,subprocess
D=Path(__file__).resolve().parent
def free(m,n):
    return all(not(m & (m>>d) & (m>>(2*d)) & (m>>(3*d))) for d in range(1,(n-1)//3+1))
def main():
    rank=(D/'rank15.bin').read_bytes();witness=(D/'rank15-witness.bin').read_bytes()
    assert len(rank)==len(witness)==32768
    truth=[0]*32768
    for m in range(32768):
        if free(m,15):truth[m]=m.bit_count();assert witness[m]==0
        else:
            truth[m]=max(truth[m^(1<<i)] for i in range(15) if (m>>i)&1)
            q=witness[m]-1;d,a=divmod(q,15);d+=1
            assert d<=4 and a+3*d<15 and all(m>>(a+t*d)&1 for t in range(4))
            assert truth[m]==max(truth[m^(1<<(a+t*d))] for t in range(4))
    assert list(rank)==truth
    partitions=json.loads((D/'rank15-partitions.json').read_text())
    for parts in partitions:
        allbits=0
        for m in parts:
            assert (m&allbits)==0
            allbits|=m;pts=[i for i in range(45) if m>>i&1]
            assert pts and len(pts)<=15
            if len(pts)>1:assert all(x-y==pts[1]-pts[0] for y,x in zip(pts,pts[1:]))
        assert allbits==(1<<45)-1
    randomizer=random.Random(5082435);tests=[]
    masks=[int(x) for x in (D/'sample22.txt').read_text().split()+(D/'sample21.txt').read_text().split()]
    for j in range(256):
        mask=randomizer.choice(masks);pts=sorted(randomizer.sample(range(45),randomizer.randint(7,12)))
        need=randomizer.randint(2,min(9,len(pts)))
        can=any(free(mask|sum(1<<(45+x) for x in subset),90) for subset in combinations(pts,need))
        tests.append([mask,sum(1<<x for x in pts),need,can])
    # Cariboni's explicit length-88 40-point example, included in OEIS A003003.
    import re
    upstream=(D.parents[2]/'lower/cariboni-witnesses.txt').read_text()
    pts=[int(x)-1 for x in re.search(r'^a\(88\)=40 from \{([^}]+)\}',upstream,re.M)[1].split(',')]
    m=sum(1<<x for x in pts if x<45);r=[x-45 for x in pts if x>=45]
    assert len(r)==19 and m.bit_count()==21
    tests.append([m,(1<<45)-1,19,True])
    cmd=[str(D/'controls')]
    raw=subprocess.check_output(cmd,input=''.join(f'{m} {v} {n}\n' for m,v,n,_ in tests),text=True)
    verdicts=[bool(int(v)) for v in raw.split()];assert verdicts==[q[-1] for q in tests]
    (D/'control-inputs.json').write_text(json.dumps(tests,separators=(',',':'))+'\n')
    result={'rank_rows_checked_against_independent_subset_dp':len(truth),'exact_affine_partitions':len(partitions),
      'explicit_right_domains_checked':len(tests)-1,'positive_controls':sum(verdicts),'negative_controls':len(tests)-sum(verdicts),
      'length88_witness_extension':{'prefix_size':21,'known_feasible_suffix':19,'source':'https://oeis.org/A003003/a003003.txt'},
      'table_sha256':hashlib.sha256(rank).hexdigest(),'row_witness_sha256':hashlib.sha256(witness).hexdigest()}
    (D/'control-verdict.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
if __name__=='__main__':main()
