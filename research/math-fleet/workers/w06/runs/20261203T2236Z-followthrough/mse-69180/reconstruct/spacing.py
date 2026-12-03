import numpy as np
from itertools import combinations
import json
from analyze import DIR,graph

def numeric(points):
    return np.asarray(points,dtype=np.float64) @ np.array([1.,(1+np.sqrt(5))/2])
def projection_distance2(origins,delta,length2,points):
    t=np.clip(np.einsum('ij,ij->i',points-origins,delta)/length2,0,1)
    r=points-origins-t[:,None]*delta
    return np.einsum('ij,ij->i',r,r)
def distances_for(pairs,vertices):
    p=vertices[pairs[:,0]];q=vertices[pairs[:,1]];d=q-p
    norms=np.einsum('ij,ij->i',d,d)
    for i,(a,b) in enumerate(pairs):
        raw=np.cross(d[i],d);den=np.einsum('ij,ij->i',raw,raw)
        s_num=np.einsum('ij,ij->i',np.cross(p-p[i],d),raw);t_num=np.einsum('ij,ij->i',np.cross(p-p[i],d[i]),raw)
        finite=(den>1e-18)&(s_num>=0)&(s_num<=den)&(t_num>=0)&(t_num<=den)
        mask=np.isin(pairs[:,0],(a,b))|np.isin(pairs[:,1],(a,b))
        sd=np.sum(raw*(p-p[i]),axis=1);dist=np.full(len(d),np.inf)
        dist[finite]=sd[finite]**2/den[finite]
        for ps in [p[i],q[i]]:dist=np.minimum(dist,projection_distance2(p,d,norms,ps))
        for ps in [p,q]:
            dx=ps-p[i];proj=np.clip((dx*d[i]).sum(axis=1)/norms[i],0,1)
            err=dx-proj[:,None]*d[i];dist=np.minimum(dist,np.sum(err**2,axis=1))
        yield mask,dist
def summary(name):
    doc=json.loads((DIR/(name+'.json')).read_text());xyz=numeric([v['point'] for v in doc['vertices']]);edges=np.asarray(doc['edges']);seps=[]
    for i,(m,ds) in enumerate(distances_for(edges,xyz)):
        ds[m]=np.inf;seps.append((np.sqrt(ds.min()),i,int(ds.argmin())))
    angles=[]
    for i,((a,b),(p,q)) in enumerate(combinations(edges,2)):
        common=set((a,b))&set((p,q))
        if common:
            u=common.pop();v=a+b-u;w=p+q-u
            x=xyz[v]-xyz[u];y=xyz[w]-xyz[u];angles.append((np.degrees(np.arccos(np.clip(x@y/(np.linalg.norm(x)*np.linalg.norm(y)),-1,1))),u,v,w))
    print('tightest disjoint segments',min(seps),'tightest angle',min(angles))
if __name__=='__main__':summary('witness-centerline')
