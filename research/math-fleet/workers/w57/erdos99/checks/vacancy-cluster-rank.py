import itertools,json,sys
P=1000003
D=((1,0),(0,1),(-1,1))
B=lambda r: {(i,j) for i in range(-r,r+1) for j in range(-r,r+1) if max(abs(i),abs(j),abs(i+j))<=r}
add=lambda p,q:(p[0]+q[0],p[1]+q[1])
sub=lambda p,q:(p[0]-q[0],p[1]-q[1])
norm=lambda p:max(abs(p[0]),abs(p[1]),abs(p[0]+p[1]))
def canon(v):
    # translation only; all orientations enumerated
    p=min(v);return tuple(sorted(sub(q,p) for q in v))
def clusters(k):
    S={((0,0),)}
    for _ in range(1,k):
        S={canon((*v,q)) for v in S for p in v for d in B(2) if norm(d)==2 for q in [add(p,d)] if all(norm(sub(q,s))>=2 for s in v)}
    return sorted(S)
def patch(v):
    H=sorted({add(p,d) for p in v for d in B(2)}-set(v));idx={p:i for i,p in enumerate(H)}
    rows=[]
    for p,i in idx.items():
        for d in D:
            q=add(p,d)
            if q not in idx:continue
            j=idx[q];a,b=d; x,y=2*a+b,a+2*b
            r={2*i:-x,2*i+1:-y,2*j:x,2*j+1:y};rows.append({k:v%P for k,v in r.items() if v})
    piv={}
    for r in rows:
        while r:
            k=min(r);f=r[k]
            if k not in piv:
                z=pow(f,-1,P);piv[k]={i:(v*z)%P for i,v in r.items()};break
            for i,v in piv[k].items():
                z=(r.get(i,0)-f*v)%P
                if z:r[i]=z
                elif i in r:del r[i]
    return len(H),len(rows),len(piv)
def main():
    out=[]
    for k in range(1,5):
        cs=clusters(k);bad=[];ranks=[]
        for v in cs:
            n,e,r=patch(v);ranks.append([n,e,r])
            if r!=2*n-3:bad.append([v,n,e,r])
        out.append(dict(size=k,clusters=len(cs),rigid=len(cs)-len(bad),nonfull=bad,minimum_vertices=min(x[0] for x in ranks),maximum_vertices=max(x[0] for x in ranks)))
        print(k,len(cs),len(bad),flush=True)
    result=dict(prime=P,python=sys.version,results=out,scope='Exact modular rank lower bounds; no claim of actual optimizer geometry')
    with open('/mnt/data/w57-vacancy-cluster-rank.json','w') as f:json.dump(result,f,indent=2)
if __name__=='__main__':main()
