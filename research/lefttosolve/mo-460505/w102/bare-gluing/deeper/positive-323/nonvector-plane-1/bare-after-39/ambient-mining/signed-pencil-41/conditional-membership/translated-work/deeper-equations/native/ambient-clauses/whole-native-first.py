"""Find a short ambient contradiction in a selected 36-native-host signed assignment.

Only previously established positive point-plane memberships act as anchors in
this first pass. Any contradiction is reduced to explicit signed physical joins.
"""
from array import array
from collections import defaultdict,deque
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys

def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
N=2187;F=3481
small=[[sum(((x//a+y//a)%3)*a for a in (1,3,9,27)) for y in range(81)] for x in range(81)]
def add(x,y):return small[x%81][y%81]+81*small[x//81][y//81]
neg=[add(x,x) for x in range(N)]
def sub(x,y):return add(x,neg[y])
def ax(x,y):
    a=sub(x,y);return min(a,neg[a])
def main():
    w=Path(sys.argv[1]);bank=Path(sys.argv[2]);selection=json.loads(Path(sys.argv[3]).read_text());solver=load('roster',Path(sys.argv[4]));out=Path(sys.argv[5])
    chosen=dict(selection['native_rows']);assert len(chosen)==36
    original={int(a):int(b) for a,b in (l.split() for l in (w/'native-initial.txt').read_text().splitlines())}
    t=selection['assumption'][1]; labels=dict(original);owners=defaultdict(list)
    for d in (41,ax(0,add(41,t)),ax(41,t)):assert labels.setdefault(d,t)==t;owners[d].append(['pencil',41,t])
    for s,i,cs in solver.rows(bank):
        if chosen[s]!=i:continue
        for d,v in cs:assert labels.setdefault(d,v)==v;owners[d].append([s,i])
    dirs=sorted(set(labels)-set(original))
    raw=(w/'export.groups').read_bytes(); fl=(w/'physical-6118.bin').read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93' and sha256(fl).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    keys=array('I');keys.frombytes(raw)
    if sys.byteorder!='little':keys.byteswap()
    base=bytearray(len(keys));starts=[]
    for c,(k,v) in enumerate(zip(keys,fl)):
        if v:base[k]|=v
        if v==1:starts.append(c)
    parent={};size={};witness={};graph=defaultdict(list);tests=0;links=0
    def root(k):
        r=k
        while r in parent:r=parent[r]
        while k!=r:prev=parent[k];parent[k]=r;k=prev
        return r
    def witness_of(r):
        return witness.get(r,r if base[r] else -1)
    def path(k,target):
        if k==target:return []
        prev={k:(None,None)};todo=deque([k])
        while todo:
            v=todo.popleft()
            if v==target:break
            for c,e in graph[v]:
                if c not in prev:prev[c]=(v,e);todo.append(c)
        result=[];v=target
        while v!=k:v,e=prev[v];result.append(e)
        return result
    for p in starts:
        f,x=divmod(p,N)
        for a in dirs:
            s=labels[a]
            for u in (a,neg[a]):
                y=add(x,u);z=sub(s,add(x,y))
                if y>=z:continue
                tests+=1;c=keys[f*N+y];d=keys[f*N+z];r=root(c);q=root(d)
                if r==q:continue
                left=witness_of(r);right=witness_of(q);edge=(f,x,y,z,a,s)
                if left>=0 and right>=0 and base[left]!=base[right]:
                    used=path(c,left)+[edge]+path(d,right)
                    rows=sorted(set(used));assumptions=sorted({(e[4],e[5]) for e in rows})
                    data={'specimen':323,'status':'inconsistent-native-selection','pencil_source':selection['assumption'],'source_classes_sha256':sha256(raw).hexdigest(),'source_flags_sha256':sha256(fl).hexdigest(),'clauses':[list(k) for k in assumptions],'sources':[[a,s,owners[a]] for a,s in assumptions],'steps':rows,'touching_baseline':[left,base[left],right,base[right]],'assigned_direction_count':len(labels),'inspected_line_equalities':tests,'previous_merges':links}
                    out.write_text(json.dumps(data,separators=(',',':'))+'\n')
                    print('conflict',len(rows),'physical signed lines',assumptions,'after',tests,'checks',flush=True);return
                graph[c].append((d,edge));graph[d].append((c,edge))
                if size.get(r,1)<size.get(q,1):r,q=q,r
                parent[q]=r;size[r]=size.get(r,1)+size.pop(q,1);witness.pop(q,None)
                if left>=0 or right>=0:witness[r]=left if left>=0 else right
                links+=1
    data={'specimen':323,'status':'first-physical-layer-consistent','pencil_source':selection['assumption'],'assigned_direction_count':len(labels),'all_initial_anchors':len(starts),'tested':tests,'merges':links}
    out.write_text(json.dumps(data,separators=(',',':'))+'\n');print(data,flush=True)
if __name__=='__main__':main()
