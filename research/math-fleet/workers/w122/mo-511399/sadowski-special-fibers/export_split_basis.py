"""Export one verified-power candidate for each split prime dividing the norm."""
from pathlib import Path
import subprocess,sys,json,gzip,base64
from export_compact import gp,root
def export(D,k):
    src="""
default(parisizemax,520000000);
D=FIELD;k=COEFF;B=bnfinit(x^2-D,1);F=factor(k);P=select(p->#idealprimedec(B,p)==2,Vec(F[,1]));cz=B.cyc;
ids=vector(#P,i,idealpow(B,idealprimedec(B,P[i])[1],2));
R=vector(#ids,i,my(v=bnfisprincipal(B,ids[i],0));if(#cz,lcm(vector(#cz,j,cz[j]/gcd(cz[j],v[j]))),1));
gen(i)={my(v=bnfisprincipal(B,idealpow(B,ids[i],R[i]),7));if(v[1]!=0*v[1],error("incomplete relation"));v[2]};
M=concat([bnfunits(B)[1][1]],vector(#P,i,gen(i)));
T=Set(concat(vector(#M,i,Vec(M[i][,1]))));
A=vector(#T,i,my(z=lift(nfbasistoalg(B,T[i])),q=denominator(z));[polcoef(q*z,0),polcoef(q*z,1),q]);
E=vector(#M,i,vector(matsize(M[i])[1],j,[setsearch(T,M[i][j,1])-1,M[i][j,2]]));
print([D,k,P,R,A,E]);
""".replace('FIELD',str(D)).replace('COEFF',str(k))
    p=subprocess.run([str(gp),'-fq','-s','100000000'],input=src,text=True,capture_output=True,check=True)
    errors=[line for line in p.stderr.splitlines() if "Warning: increasing stack size" not in line and "Warning: new maximum stack size" not in line]
    if errors:raise ValueError("\n".join(errors)[:900])
    d=json.loads(p.stdout);assert d[:2]==[D,k] and len(d[2])==len(d[3])==len(d[5])-1
    target=root/f'split-basis-{D}.json.gz.b64'
    target.write_text(base64.b64encode(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0)).decode()+'\n')
    print(D,list(zip(d[2],d[3])),len(d[4]),target.stat().st_size,flush=True)
if __name__=='__main__':export(*map(int,sys.argv[1:]))
