"""Classify exact simultaneous-triangular solutions on centered rational index lines."""
from collections import Counter, deque
from fractions import Fraction
from math import gcd, isqrt


def graph(u,v):
    p,q=u*u,v*v
    kfinal=(p-q)//8
    assert 8*kfinal==p-q
    starts=[(b,-p*b) for b in range(1,10) if -p*b>=-q]
    known=set(starts);todo=deque(starts);edges={};pred={}
    while todo:
        s=todo.popleft();b,k=s
        targets=[]
        for a in range(10):
            z=10*k+q*abs(a-b)-p*a
            if -q<=z<=p:
                t=(a,z);targets.append(t);pred.setdefault(t,[]).append(s)
                if t not in known:known.add(t);todo.append(t)
        edges[s]=targets
    final={s for s in edges if s[1]==kfinal}
    co=set(final);todo=deque(final)
    while todo:
        for t in pred.get(todo.popleft(),[]):
            if t not in co:co.add(t);todo.append(t)
    return [s for s in starts if s in co],{s:[t for t in edges[s] if t in co] for s in co},final


def classify(u,v):
    starts,edges,final=graph(u,v)
    if not edges:return 'empty',0,[],0
    indegree=dict.fromkeys(edges,0)
    for s,targets in edges.items():
        for t in targets:indegree[t]+=1
    todo=deque(s for s,k in indegree.items() if not k);order=[]
    while todo:
        s=todo.popleft();order.append(s)
        for t in edges[s]:
            indegree[t]-=1
            if not indegree[t]:todo.append(t)
    if len(order)!=len(edges):return 'cyclic',None,[],None
    ways={};height={}
    for s in reversed(order):
        ways[s]=int(s in final)+sum(ways[t] for t in edges[s])
        height[s]=1+max((height[t] for t in edges[s]),default=0)
    count=sum(ways[s] for s in starts); pairs=[];tested=0
    stack=[(s,s[0]) for s in starts]
    while stack:
        s,m=stack.pop()
        if s in final:
            tested+=1
            if (8*m+1)%(v*v)==0:
                z=(8*m+1)//(v*v); w=isqrt(z)
                if w*w==z and w%2:
                    n=(v*w-1)//2;j=(u*w-1)//2
                    assert n*(n+1)//2==m
                    ds=list(map(int,str(m)))
                    out=int('0'+''.join(str(abs(a-b)) for a,b in zip(ds,ds[1:])))
                    assert out==j*(j+1)//2
                    pairs.append((n,j,m))
        stack.extend((t,10*m+t[0]) for t in edges[s])
    assert tested==count
    return 'finite',count,pairs,max(height[s] for s in starts)


def main():
    import sys,json
    cap=int(sys.argv[1]);out={};counts=Counter();pairs=[];length=0;nwords=0
    for v in range(3,cap+1,2):
        for u in range(1,v,2):
            if gcd(u,v)!=1:continue
            kind,words,z,height=classify(u,v)
            counts[kind]+=1
            key=str(Fraction(u,v));out[key]={'status':kind,'words':words,'solutions':z if kind!='cyclic' else None,'max_digits':height}
            if words is not None:nwords+=words;length=max(length,height)
            pairs.extend((key,*s) for s in z)
    print('odd centered lines',dict(sorted(counts.items())),'finite words',nwords,'maximum digits',length)
    print('complete pairs (ratio,input index,output index,input):',pairs)
    print('cyclic lines:',', '.join(k for k,v in out.items() if v['status']=='cyclic'))
    with open(sys.argv[2],'w') as f:json.dump(out,f,indent=2);f.write('\n')


if __name__=='__main__':main()
