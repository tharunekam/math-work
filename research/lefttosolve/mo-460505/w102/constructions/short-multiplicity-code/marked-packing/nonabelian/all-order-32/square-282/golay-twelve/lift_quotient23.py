"""Check affine lifts of projected four-pencil packings, retaining explicit ternary row-sum certificates."""
from pathlib import Path
import json
import numpy as np
from quotient23 import add,canon,neg,mask,alllines
ROOT=Path(__file__).resolve().parent


def points(b):return [i for i in range(27) if b&(1<<i)]
def lo(v):return np.array([(v//3**i)%3 for i in range(3)],dtype=int)

def equations(record,colors=(0,1,2,3)):
    C=json.loads((ROOT/'golay-support.json').read_bytes())['projective_ray_numbers'];A=13;B=record['medium_ray'];T=sorted(set(range(27))-set(record['holes']));index={x:i for i,x in enumerate(T)};quad=[*C[:3],A];n=3*len(T);rhs=[];names=[];addl=[]
    allpencils=[p for p in record['three_maximum_matchings']]+[[*record['medium_triples'],record['medium_pair']]]
    def entry(i,block,b,description):
        ids=points(block);h=lo(quad[i]);m=np.zeros((3,n),dtype=int);v=np.zeros(3,dtype=int)
        if b is None:
            assert len(ids)==3 and block in alllines
            for x in ids:m[:,3*index[x]:3*index[x]+3]+=np.eye(3,dtype=int)
        else:
            x,y=ids;d=add(y,neg[x]);assert canon(d)==canon(b//27);sg=1 if d==b//27 else -1;v=sg*lo(b)
            m[:,3*index[y]:3*index[y]+3]+=np.eye(3,dtype=int);m[:,3*index[x]:3*index[x]+3]-=np.eye(3,dtype=int)
        p=next(j for j in range(3)if h[j]);pivot=h[p]
        for j in range(3):
            if j==p:continue
            eq=(pivot*m[j]-h[j]*m[p])%3;r=int((pivot*v[j]-h[j]*v[p])%3);rhs.append(np.append(eq,r));names.append([i,description,ids,p,j])
        addl.append((m[p]%3,int(v[p]%3)))
    for i,blocks in enumerate(allpencils):
        if i not in colors:continue
        assert sum(b.bit_count() for b in blocks)==len(T) and sum(blocks)==mask(T)
        if i<3:
            entry(i,blocks[0],None,'sole triple')
            for k,b in enumerate([*C[3:],B]):entry(i,blocks[k+1],b,b)
        else:
            for b in blocks[:-1]:entry(i,b,None,'sole triple')
            entry(i,blocks[-1],B,B)
    for i in colors:
        for j in [j for j in colors if j<i]:assert all((a&b).bit_count()<=1 for a in allpencils[i] for b in allpencils[j])
    for j in range(1,11):
        v=[allpencils[i][j] for i in range(3) if i in colors]+([record['medium_pair']] if j==10 and 3 in colors else []);assert sum(t.bit_count() for t in v)==(sum(v)).bit_count()
    return np.array(rhs),names,addl

def refute(M):
    n=M.shape[1]-1;a=M.copy();ops=np.eye(len(M),dtype=int);i=0
    for j in range(n):
        rows=np.flatnonzero(a[i:,j]);
        if not len(rows):continue
        z=i+rows[0];a[[i,z]]=a[[z,i]];ops[[i,z]]=ops[[z,i]];scale=a[i,j];a[i]=scale*a[i]%3;ops[i]=scale*ops[i]%3
        alpha=a[:,j].copy();alpha[i]=0;a=(a-alpha[:,None]*a[i])%3;ops=(ops-alpha[:,None]*ops[i])%3;i+=1
    bad=np.flatnonzero(a[i:,-1]);
    if not len(bad):return i,None
    r=i+bad[0];cert=ops[r]*a[r,-1]%3;assert np.all((cert@M)%3==np.r_[np.zeros(n,dtype=int),1])
    return i,[[int(j),int(x)] for j,x in enumerate(cert) if x]

def main():
    ans=[]
    for r in json.loads((ROOT/'quotient23-positive.json').read_bytes()):
        M,names,_=equations(r);rank,w=refute(M);print('medium',r['medium_ray'],'equations',len(M),'rank',rank,'lift obstruction',bool(w),flush=True);ans.append({'medium':r['medium_ray'],'coefficient_rank':rank,'equations':len(M),'number_of_unknowns':M.shape[1]-1,'mathematical_row_labels':names,'ternary_inconsistency_witness':w});
    (ROOT/'quotient-lift-certificates.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
if __name__=='__main__':main()
