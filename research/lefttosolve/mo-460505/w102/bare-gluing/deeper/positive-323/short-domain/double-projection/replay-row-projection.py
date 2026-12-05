"""Materialize and independently replay physical proofs for one double-host row."""
import hashlib
import importlib.util
from array import array
from pathlib import Path

HERE=Path(__file__).resolve().parent
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
core=module('verify-double-host-conflicts')
three=module('replay-three-plane-cases')
N,F=core.N,core.F
physical_hash={1857:core.FLAGS_HASH,1861:"12bf06ccbd2db814dd29575c1b8660ad047d79454fb694ecf09b554985cbf5d7"}
label_hash={1857:core.GROUP_HASH,1861:"644c029b43900b3a9696866f2eb6fee0221c4fc3f1fc4deef1ec1bc083abef9f"}

def build_state(root,geometry,row):
    k=row['prior'];flag=(root/f'flags-{k}.bin').read_bytes();labels=(root/f'classes-{k}.bin').read_bytes()
    assert hashlib.sha256(flag).hexdigest()==physical_hash[k] and hashlib.sha256(labels).hexdigest()==label_hash[k]
    gb=geometry.read_bytes();assert hashlib.sha256(gb).hexdigest()=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323'
    T=array('h');T.frombytes(gb[:2*N]);hosts=[]
    first=[list(map(int,l.split()))for l in (root/f'first-{k}.tsv').read_text().splitlines()]
    for table in (first,row['table']):
        points={0}
        for d,s in table:
            assert T[d]<0 or T[d]==s
            T[d]=T[core.neg[d]]=s;points.update((d,core.neg[d]))
        assert len(points)==27 and all(core.add(x,y) in points for x in points for y in points)
        hosts.append(points)
    return flag,memoryview(labels).cast('I'),T,hosts

def restore_path(root,geometry,row,lines):
    flag,K,T,H=build_state(root,geometry,row)
    parts=[s.split() for s in lines]
    direct=next((r for r in parts if r[0]=='literal'),None)
    if direct:
        d,kind,i,j=map(int,direct[1:5]);context=list(map(int,direct[5].strip(',').split(',')))
        context+=([0]*6);required=[[d,kind,i,j,*context[:6]]]
        start,end=(K[i],K[j]) if flag[i]==1 else (K[j],K[i])
    else:
        path=next(r for r in parts if r[0]=='path');start,end,n=map(int,path[1:])
        required=[list(map(int,r[1:]))for r in parts if r[0]=='edge'];assert len(required)==n
    pts=[[x for x,b in enumerate(flag[f*N:(f+1)*N]) if b==1]for f in range(F)]
    proof={'start':start,'end':end,'edges':[]};forests={}
    for d,kind,i,j,f,w,q,h,v,p in required:
        L=[0,d,core.sub(T[d],d)];owners=[[f,w,q]] if kind==1 else [[f,w,q],[h,v,p]]
        pair=[core.add(i%N,w),core.add(j%N,w)] if kind==1 else [q,p]
        events=[]
        if kind!=3:
            if d not in forests:forests[d]=core.pencil_records(L,T,H,pts)
            groups,raw=forests[d];B=groups.get(pair[0],{pair[0]});assert pair[1] in B
            events=[e for e in raw if e[0] in B]
        proof['edges'].append(dict(d=d,kind=kind,owners=owners,cells=[i,j],shared_component=pair,events=events))
    verify_path(flag,K,T,H,proof);return proof

def verify_path(flag,K,T,H,proof):
    c=proof['start'];assert flag[c]==1 and K[c]==c
    for e in proof['edges']:
        d=e['d'];L=[0,d,core.sub(T[d],d)];assert T[d]>=0 and len(set(L))==3
        i,j=e['cells'];owners=e['owners'];f,w,q=owners[0]
        for a,s,x in owners:
            assert x not in L and flag[a*N+core.sub(x,s)]==1
            assert sum(flag[a*N+core.sub(z,s)]==1 for z in L)>=2
        if e['kind']==1:
            assert len(owners)==1 and i//N==j//N==f
            assert e['shared_component']==[core.add(i%N,w),core.add(j%N,w)]
        else:
            assert len(owners)==2;h,v,p=owners[1];assert i//N==f and j//N==h
            assert e['shared_component']==[q,p]
            if e['kind']==2:assert core.add(i%N,w)==core.add(j%N,v)
            else:
                assert e['kind']==3 and core.add(i%N,w)==p and core.add(j%N,v)==q
                assert e['events']==[]
        if e['kind']!=3:core.replay_component(L,T,H,flag,e)
        assert c in (K[i],K[j]);c=K[j] if c==K[i] else K[i]
    assert c==proof['end'] and K[c]==c and flag[c]==2

def verify_translates(flags,T,lines):
    consequence=[]
    for row in lines:
        tokens=row.split();kind=tokens[0];v=list(map(int,tokens[1:]))
        if kind=='bounded':assert len(v)==3;continue
        if kind=='known':
            d,s,*w=v;axes,t=three.line(flags,w);assert d in axes and T[d]==s and t!=s
        elif kind=='three':
            d,f,x,y,z,*w=v;axes,t=three.line(flags,w)
            assert d in axes and three.rep(three.sub(x,y))==d and z==three.sub(t,three.add(x,y))
            assert flags[f*N+x]==flags[f*N+y]==1 and flags[f*N+z]==2
        elif kind=='incompatible':
            d=v[0];first,t=three.line(flags,v[1:9]);second,s=three.line(flags,v[9:])
            assert d in first and d in second and t!=s
        elif kind=='join':
            f,x,y,z,d,s=v;assert x!=y and three.rep(three.sub(x,y))==d and T[d]==s
            assert z==three.sub(s,three.add(x,y)) and flags[f*N+x]==flags[f*N+y]==1 and flags[f*N+z]==2
        elif kind=='forced':
            d,*w=v;axes,t=three.line(flags,w);assert d==min(axes) and T[d]<0
            consequence.append([d,t]);continue
        else:raise ValueError(kind)
        return 'excluded',consequence
    return 'bounded',consequence
