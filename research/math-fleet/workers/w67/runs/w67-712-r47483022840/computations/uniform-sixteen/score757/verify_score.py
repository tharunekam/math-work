"""Check the arithmetic combination of the bounded native conditional censuses."""
from itertools import combinations
from math import comb
from pathlib import Path
import gzip,hashlib,json,os,sys,subprocess,tempfile
R=Path(__file__).resolve().parent
def run(args,**kw):return subprocess.run(args,check=True,cwd=R,**kw)
def main():
    T=list(combinations(range(16),3))
    labels=[0]*6+[1]*5+[2]*5
    def ordinary(t):
        v=sorted(labels[i] for i in t)
        if len(set(v))==3:return True
        if len(set(v))!=2:return False
        repeat=next(x for x in set(v) if v.count(x)==2)
        return v.count((repeat+1)%3)==1
    H={t for t in T if ordinary(t)}
    A={(i,j) for i in range(16) for j in range(16) if labels[j]==(labels[i]+1)%3}
    assert len(H)==335 and len(A)==85
    assert all(any(t not in H for t in combinations(S,3))for S in combinations(range(16),4))
    assert all((j,i)not in A for i,j in A)
    assert all(tuple(sorted((i,j,k)))not in H for i,j in A for k in range(16) if j<k and (i,k)in A)
    print('Explicit cyclic construction: E=335, A=85, B=755',flush=True)
    # Check the historical roster against the adjacent native coverage receipt.
    assert json.loads((R/'ordinary335-census.json').read_text())['ordinary_extremizers_up_to_isomorphism']==958
    packed=gzip.decompress((R/'markstrom-335.gz').read_bytes())
    assert len(packed)==958*70
    words=[''.join(str((packed[70*j+i//8]>>(i%8))&1) for i in range(560)) for j in range(958)]
    assert all(x.count('1')==335 for x in words)
    with tempfile.TemporaryDirectory(dir=R) as d:
        exe=Path(d)/'arc'
        run([os.getenv('CC','cc'),'-std=c11','-O3','-mpopcnt','arc-filter.c','-o',exe])
        check=run([exe,'16','86'],input=('\n'.join(words)+'\n').encode(),capture_output=True)
        assert check.stdout==b'' and check.stderr.startswith(b'parents=958 feasible=0 ')
        print('E335 maximum arc threshold:',check.stderr.decode().strip(),flush=True)
    # Replay both independent exact checks on the E333 residual hole shapes.
    receipt=(R/'residual333-receipt.json').read_bytes()
    assert hashlib.sha256(receipt).hexdigest()=='5d5449ecd2df3bfc96a450e14365998782a41bcaf8db3e21d159d1360bb8c24a'
    ref=json.loads(receipt)
    got=run([sys.executable,'run333.py'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    assert got.stdout.decode()==ref['output']
    print('E333/A92 residual hole-shape checker matched the archived double replay.',flush=True)
    # Read the full E218/H16 and E173-direction receipts generated on their pinned inputs.
    evidence=json.loads((R/'E218-summary.json').read_text())
    assert evidence['e']==218 and evidence['n']==14 and evidence['source_parents']==156674
    assert evidence['types']==evidence['hole16_labelled']==0
    assert (R/'direct173.log').read_text().strip().endswith('valid=0 distinct_words=0')
    cutoff=217
    for n in (15,16):cutoff=n*cutoff//(n-3)
    assert cutoff==333
    # All integer outdegree sequences satisfy choose(d,2)>=5*d-15 and the balanced sequence minimizes the sum.
    assert all(comb(d,2)>=5*d-15 for d in range(16))
    dp={0:0}
    for _ in range(16):
        nxt={}
        for a,f in dp.items():
            for d in range(16):nxt[a+d]=min(nxt.get(a+d,10**5),f+comb(d,2))
        dp=nxt
    assert 560-334-dp[90]==16 and 560-333-dp[92]==7
    frontier=[]
    for e in range(336): # Checked ordinary maximum 335.
        for a in range(121):
            if 2*e+a>=758 and e+dp[a]<=560 and (e!=335 or a<=85):
                frontier.append((e,a))
                assert (e==333 and a>=92 and 560-e-dp[a]<=7) or (e==334 and a>=90 and 560-e-dp[a]<=16)
                assert 120-a<=30
    assert sorted({e for e,a in frontier})==[333,334]
    print('Rounding gives E14<=217, E15<=271, E16<=333 for H<=16 with at most 30 blanks.',flush=True)
    print('All B>=758 candidates belong to the excluded E333/A>=92 or E334/A>=90 strata.',flush=True)
    print('Sixteen-colour uniform score lies in [755,757]; ordered density is at most 2271/4096.',flush=True)
if __name__=='__main__':main()
