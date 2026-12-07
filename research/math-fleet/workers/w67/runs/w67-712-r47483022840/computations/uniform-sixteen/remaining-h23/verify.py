"""Check signed integer contradictions for each excluded profile without calling a solver."""
import collections,gzip,hashlib,json,subprocess
from pathlib import Path
import constraints,patterns
R=Path(__file__).resolve().parent
def main():
    source=R/'profiles.json';profile=json.loads(source.read_bytes())
    certs=json.loads(gzip.decompress((R/'certificates.json.gz').read_bytes()))
    prefix=subprocess.run(['node',R/'recompute-prefix.cjs'],capture_output=True,check=True)
    assert prefix.stdout==(R/'prefix.json').read_bytes()
    regenerated=subprocess.run(['node',R/'patterns.cjs'],check=True,capture_output=True)
    assert regenerated.stdout==gzip.decompress((R/'patterns.jsonl.gz').read_bytes())
    seen=set();counts=collections.Counter();groups=collections.Counter()
    for entry in certs:
        i=entry['i'];assert type(i) is int and 0<=i<len(profile) and i not in seen;seen.add(i)
        fam=entry['family'];assert fam in ['ordinary','pattern'];counts[fam]+=1;patterns.CURRENT=i
        build=patterns.build if fam=='pattern'else constraints.build
        ub,eq,maxima=build(profile[i],entry['subsets'])
        rows=ub+eq+[({j:-v for j,v in a.items()},-b)for a,b in eq]
        weight=[0]*len(maxima);right=0
        for j,v in entry['weights']:
            assert type(j) is int and 0<=j<len(rows) and type(v) is int and v>0
            row,b=rows[j];right+=v*b
            for k,c in row.items():weight[k]+=c*v
        left=sum(min(0,z)*hi for z,hi in zip(weight,maxima))
        assert left>right,(i,left,right)
        groups[(fam,entry['subsets'])]+=1
    assert len(profile)==472 and counts=={'ordinary':273,'pattern':34} and len(seen)==307
    remaining=[i for i in range(len(profile))if i not in seen]
    print(json.dumps({'prefix':json.loads(prefix.stdout),'checked':dict(counts),'remaining':len(remaining),'remaining_indices':remaining,'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest()},indent=2))
if __name__=='__main__':main()
