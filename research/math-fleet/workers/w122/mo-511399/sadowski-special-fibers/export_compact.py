"""Obtain explicit factored candidates from PARI for independent arithmetic checks."""
from pathlib import Path
import subprocess,sys,json,gzip,base64
root=Path(__file__).resolve().parent
gp=root.parents[1]/'verification/mo-511399/pari-local/gp-2.17'
def generate(D,k):
    src="""
D=FIELD;k=COEFF;B=bnfinit(x^2-D,1);
M=concat([bnfunits(B)[1][1]],bnfisintnorm(B,k^2,1));
terms=Set(concat(vector(#M,i,Vec(M[i][,1]))));
amat=vector(#terms,i,my(w=lift(nfbasistoalg(B,terms[i])),q=denominator(w));[polcoef(q*w,0),polcoef(q*w,1),q]);
rows=vector(#M,i,vector(matsize(M[i])[1],j,[setsearch(terms,M[i][j,1])-1,M[i][j,2]]));
print([D,k,amat,rows]);
""".replace('FIELD',str(D)).replace('COEFF',str(k))
    p=subprocess.run([str(gp),'-fq','-s','128000000'],input=src,text=True,capture_output=True,check=True)
    if p.stderr:raise ValueError(p.stderr[:600])
    r=json.loads(p.stdout);assert r[:2]==[D,k]
    f=root/f'compact-candidates-{D}.json.gz.b64'
    f.write_text(base64.b64encode(gzip.compress(json.dumps(r,separators=(',',':')).encode(),mtime=0)).decode()+'\n')
    print(D,'factors',len(r[2]),'expressions',len(r[3]),'max coefficient bits',max(max(abs(n).bit_length() for n in a) for a in r[2]),'packed',f.stat().st_size,flush=True)
if __name__=='__main__':
    for D in map(int,sys.argv[1:]):generate(D,251972598)
