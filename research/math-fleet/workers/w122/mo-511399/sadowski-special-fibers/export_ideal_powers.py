"""Construct explicit candidate generators for powers of every ideal of norm k squared."""
from pathlib import Path
import subprocess,sys,json,gzip,base64
from export_compact import gp,root
def run(D,k):
    prog="""
D=FIELD;k=COEFF;B=bnfinit(x^2-D,1);fs=factor(k);ids=[matid(2)];
for(i=1,matsize(fs)[1],p=fs[i,1];e=fs[i,2];v=idealprimedec(B,p);if(#v==1,choices=[idealpow(B,v[1],2*e/v[1].f)],choices=vector(2*e+1,j,idealmul(B,idealpow(B,v[1],j-1),idealpow(B,v[2],2*e-j+1))));ids=concat(vector(#ids,i,vector(#choices,j,idealmul(B,ids[i],choices[j])))));
cz=B.cyc;ns=vector(#ids,i,my(v=bnfisprincipal(B,ids[i],0));if(#cz,lcm(vector(#cz,j,cz[j]/gcd(cz[j],v[j]))),1));
mk(i)={my(v=bnfisprincipal(B,idealpow(B,ids[i],ns[i]),7));if(v[1]!=0*v[1],error("uncertified relation"));v[2]};
M=concat([bnfunits(B)[1][1]],vector(#ids,i,mk(i)));
terms=Set(concat(vector(#M,i,Vec(M[i][,1]))));
amat=vector(#terms,i,my(w=lift(nfbasistoalg(B,terms[i])),q=denominator(w));[polcoef(q*w,0),polcoef(q*w,1),q]);
rows=vector(#M,i,vector(matsize(M[i])[1],j,[setsearch(terms,M[i][j,1])-1,M[i][j,2]]));
print([D,k,amat,rows,concat([0],ns)]);
""".replace('FIELD',str(D)).replace('COEFF',str(k))
    p=subprocess.run([str(gp),'-fq','-s','180000000'],input=prog,text=True,capture_output=True)
    if p.stderr:raise ValueError(p.stderr[:700])
    d=json.loads(p.stdout);assert len(d[3])==len(d[4]) and all(z>=1 for z in d[4][1:])
    f=root/f'ideal-powers-{D}.json.gz.b64';f.write_text(base64.b64encode(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0)).decode()+'\n')
    print(D,'powers', {z:d[4].count(z) for z in set(d[4])},'factors',len(d[2]),'bytes',f.stat().st_size,flush=True)
if __name__=='__main__':
    for D in map(int,sys.argv[1:]):run(D,251972598)
