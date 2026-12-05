"""Replay all C00 joint Farkas inequalities and exact normalized counterexamples in the linear relaxation."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import tempfile
import endpoint_frontier as ep

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def row(mask,sign):return [(1 if sign else -1)*(2*(mask>>i&1)-1) for i in range(13)]

def main(packet):
    data=json.loads(packet.read_bytes());assert data['schema']=='w113-independent-c00-N3-duality-v1'
    ref=data['source_commit'];assert len(ref)==40 and all(c in '0123456789abcdef' for c in ref)
    def git(*args):return subprocess.check_output(['git',*args])
    with tempfile.TemporaryDirectory() as td:
        temp=Path(td);ep.load_inputs(temp);base=ep.read_base(temp,0)
        assert data['base_rows']==base['base']
        allnodes=dict(base['nodes']);pending=[]
        for k,oid in enumerate(data['source_blobs']):
            p=str(ep.state_file(0,k));assert git('rev-parse',ref+':'+p).decode().strip()==oid
            raw=git('cat-file','blob',oid);assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid
            d=json.loads(lzma.decompress(raw));ep.validate_partition(base,d,k);assert allnodes.keys().isdisjoint(d['nodes'])
            allnodes.update(d['nodes']);pending.extend(d['pending'])
        masks={p:n['mask'] for p,n in allnodes.items() if n['kind']=='split'}
        assert pending==data['ordered_pending'] and len(set(pending))==len(pending) and masks==data['source_node_masks']
    v=data['first_high'];w=data['second_high']
    assert v==row(sum(1<<i for i in (2,3,5,7,8,10,11)),True) and w==row(sum(1<<i for i in (2,3,5,7,8,10,12)),True)
    def context(p):return data['base_rows']+[row(masks[p[:j]],s=='1') for j,s in enumerate(p)]
    witnesses=data['ancestor_certificates']
    for p,z in witnesses.items():
        R=context(p);a=z['first_high'];b=z['second_high'];s=z['scale'];terms=z['terms']
        assert all(type(x) is int for x in (a,b,s)) and a>=0 and b>=0 and a+b==s>0
        assert all(type(i) is int and 0<=i<len(R) and type(k) is int and k>0 for i,k in terms)
        assert all(sum(k*R[i][j] for i,k in terms)+a*v[j]+b*w[j]==0 for j in range(13))
    covered=sorted(p for p in pending if any(p[:j] in witnesses for j in range(len(p)+1)))
    assert covered==data['covered_broad_paths']
    points=data['positive_points_for_relaxed_linear_intersections']
    assert set(covered).isdisjoint(points) and set(covered)|set(points)==set(pending) and data['unclassified']==[]
    for p,(d,x) in points.items():
        assert type(d) is int and d>0 and len(x)==13 and all(type(i) is int for i in x) and sum(x)==d
        assert all(dot(c,x)>=0 for c in context(p)) and dot(v,x)>0 and dot(w,x)>0
    print(json.dumps({'source_commit':ref,'broad_paths':len(pending),'jointly_excluded':len(covered),'exact_prefix_certificates':len(witnesses),'positive_relaxed_points':len(points),'coefficient_equalities':13*len(witnesses),'unclassified':0}),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('packet',type=Path);main(ap.parse_args().packet)
