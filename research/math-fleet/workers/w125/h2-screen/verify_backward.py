"""An independent 10-adic sieve. It never enumerates or approximates a forward orbit."""
import argparse,json,math
from pathlib import Path


def difference_chunk(x):
    a,b,c,d,e=map(int,str(x).zfill(5));return 1000*abs(a-b)+100*abs(b-c)+10*abs(c-d)+abs(d-e)


def screen(v,c,tab):
    m=v*v
    squares={c*a*a%m for a in range(m)}
    # Sixteen output places come from seventeen input places. A compatible expansion
    # cannot be eliminated by any one of these necessary congruences.
    modulus=10**16
    inv=pow(m,-1,10*modulus)
    candidates=[]; count=0
    for r in squares:
        if 9*r%m==0:continue
        count+=1
        x=(-r*inv)%(10*modulus)
        suffix=0;place=1
        for _ in range(4):
            suffix+=place*tab[x%100000];x//=10000;place*=10000
        t=(-m*suffix)%modulus
        if t<=m and t%m in squares:candidates.append([r,t])
    return count,candidates


def run(bound,out):
    tab=[difference_chunk(n) for n in range(100000)]
    results=[]
    for v in range(1,bound+1):
        if math.gcd(v,10)>1:continue
        for c in (2,5):
            k,z=screen(v,c,tab);results.append(dict(v=v,c=c,nonconstant_input_residues=k,survivors=z))
    reduce_depth(results)
    Path(out).write_text(json.dumps(results,indent=2)+'\n');print(len(results),'denominator,scale pairs;',sum(x['nonconstant_input_residues'] for x in results),'nonconstant residues;',sum(len(x['survivors']) for x in results),'survivors')

def reduce_depth(results):
    for row in results:
        v=row['v'];m=v*v
        counts={16:len(row['survivors'])}
        for width in (32,64,128,256,512,1024,2048):
            if not row['survivors']:break
            modulus=10**width
            inv=pow(m,-1,modulus*10)
            kept=[]
            for r,t in row['survivors']:
                digits=str((-r*inv)%(10*modulus)).zfill(width+1)
                dif=int(''.join(str(abs(int(x)-int(y)))for x,y in zip(digits,digits[1:])))
                if (m*dif+t)%modulus==0:kept.append([r,t])
            row['survivors']=kept;counts[width]=len(kept)
        row['survivors_by_precision']=counts
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('bound',type=int);p.add_argument('out');a=p.parse_args();run(a.bound,a.out)
