"""Certify whole remaining families by common divisors on bounded residue classes."""
import csv,json,math
from pathlib import Path
from common_divisors import short_basis,minimal_relation

def common(A,d,l,u):
    basis=short_basis(l,u,len(str(A)))
    nums=[minimal_relation(A,*v)for v in basis]
    numerator=math.gcd(*nums)
    assert numerator%d==0 and math.gcd(numerator,10*A)==1
    if numerator>d:
        assert (A*pow(10,l,numerator)+1)%numerator==0
        assert pow(10,u,numerator)==1
    return numerator//d,basis

def main():
    old={json.loads(t)[0]for t in Path('covered-families.jsonl').read_text().splitlines()}
    old|={v[0]for t in Path('common-divisor-certificates.jsonl').read_text().splitlines() if (v:=json.loads(t))[2]>1}
    found=[];searched=[]
    mods=[4,5,7,8,9,12,15,20,21,28,35,60,84,105,420]
    for i,row in enumerate(csv.DictReader(open('all-families-100m.csv'))):
        f,c,l,u=map(int,row.values())
        if f in old:continue
        tests=[]
        for h in mods:
            proof=[]
            for r in range(h):
                v,b=common(10*c,f-10,l+u*r,u*h)
                if v==1:break
                # All terms exceed 10^(L-1); retain a proper divisor.
                assert v.bit_length()<=3*(l+u*r-1)
                proof.append([r,b,v])
            tests.append([h,len(proof)])
            if len(proof)==h:
                found.append([f,c,l,u,h,proof]);print('COVER',f,h,flush=True);break
        searched.append([f,tests])
        if len(searched)%15==0:
            Path('subprogression-cover-checkpoint.json').write_text(json.dumps({'complete_families':len(searched),'found':found,'outcomes':searched},separators=(',',':'))+'\n')
            print('checked',len(searched),'new',len(found),flush=True)
    Path('subprogression-cover-final.json').write_text(json.dumps({'complete_families':len(searched),'found':found,'outcomes':searched},separators=(',',':'))+'\n')
if __name__=='__main__':main()
