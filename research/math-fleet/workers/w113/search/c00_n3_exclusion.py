"""Certify which broad C00 cones avoid the remaining positive-positive original sector."""
import argparse
from fractions import Fraction
import hashlib
import json
import lzma
from math import lcm
from pathlib import Path
import subprocess
import tempfile
import warnings

import numpy as np
from scipy.optimize import linprog, OptimizeWarning
import endpoint_frontier as ep
import endpoint_cones as ec
warnings.filterwarnings('ignore',category=OptimizeWarning)

ANCHOR='3e00110095564e2bf194e181279eb2d602aa5c06'
N4='3893d74f843353f499164f91290e96950a84b462'
N2_LEAN='857faa71e1120f34d21d65110cee1c29ae93f99f51b8ff2c0ead2946dcfd3af8'
OPTIONS={'threads':1}

def mask_row(mask,positive):
    assert type(mask) is int and 0<mask<8191
    return tuple((1 if positive else -1)*(2*(mask>>i&1)-1) for i in range(13))

def decode(r):
    return [Fraction(float(v)).limit_denominator(10**7) for v in r]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def prove(rows,high0,high1,base):
    n=len(rows)
    system=np.array(list(rows)+[high0,high1],dtype=float).T
    eq=np.vstack((system,[0]*n+[1,1]))
    cost=[1+max(0,i-base+1)**3/20 for i in range(n)]+[0,0]
    q=linprog(cost,A_eq=eq,b_eq=[0]*13+[1],bounds=(0,None),method='highs-ds',options=OPTIONS)
    if not q.success:return None
    values=decode(q.x);den=lcm(*(x.denominator for x in values));v=[int(x*den) for x in values]
    z={'scale':den,'first_high':v[-2],'second_high':v[-1],'terms':[[i,a] for i,a in enumerate(v[:-2]) if a]}
    return z if valid(rows,high0,high1,z) else None

def valid(rows,v,w,z):
    a=z['first_high'];b=z['second_high'];scale=z['scale'];ts=z['terms']
    return (type(scale) is int and scale>0 and type(a) is int and type(b) is int and a>=0 and b>=0 and a+b==scale and len({i for i,k in ts})==len(ts) and all(type(i) is int and 0<=i<len(rows) and type(k) is int and k>0 for i,k in ts) and all(sum(k*rows[i][j] for i,k in ts)+a*v[j]+b*w[j]==0 for j in range(13)))

def interior(rows,v,w):
    A=np.array(rows,dtype=float);n=len(rows)
    constraints=np.r_[np.c_[-A,np.zeros(n)],np.array([list(-np.array(v))+[1],list(-np.array(w))+[1]])]
    q=linprog([0]*13+[-1],A_ub=constraints,b_ub=np.zeros(n+2),A_eq=[[1]*13+[0]],b_eq=[1],bounds=[(None,None)]*14,method='highs-ds',options=OPTIONS)
    if not q.success:return None
    x=decode(q.x[:13]);den=lcm(*(u.denominator for u in x));num=[int(u*den) for u in x]
    if sum(num)!=den or not all(dot(r,num)>=0 for r in rows) or min(dot(v,num),dot(w,num))<=0:return None
    return [den,num]

def git(*args):
    return subprocess.check_output(['git',*map(str,args)])

def source(ref,path):
    oid=git('rev-parse',ref+':'+str(path)).decode().strip();raw=git('cat-file','blob',oid)
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid
    return oid,json.loads(lzma.decompress(raw))

def main(out):
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as td:
        work=Path(td);ep.load_inputs(work);base=ep.read_base(work,0);masks={};owners={};blobs={};pending=[]
        for p,n in base['nodes'].items():
            owners[p]='frozen'
            if n['kind']=='split':masks[p]=n['mask']
        for k in range(4):
            oid,d=source(ANCHOR,ep.state_file(0,k));ep.validate_partition(base,d,k);blobs[str(k)]=oid
            assert owners.keys().isdisjoint(d['nodes'])
            for p,n in d['nodes'].items():
                owners[p]=k
                if n['kind']=='split':masks[p]=n['mask']
            pending.extend(d['pending'])
        assert len(pending)==len(set(pending))
        allrows=tuple(map(tuple,base['base']))
        def rows(p):return allrows+tuple(mask_row(masks[p[:i]],b=='1') for i,b in enumerate(p))
        # The W22 N4 cone has original high0 >= 0 and -high1 >= 0; all its
        # endpoint mixtures and ordinary empty-cone witnesses use weak rows.
        r4,route=ec.cone(ec.CORPUS,0,4);o4,s4=source(ANCHOR,ec.OUT/'C00'/'node4.json.xz')
        assert o4==N4 and list(map(tuple,r4[:len(allrows)]))==list(allrows)
        report=ec.inspect(s4,0,4,r4,route)
        assert report['complete_original_cone'] and report['exact_coefficient_equalities']==129857
        assert len(r4)==len(allrows)+3 and r4[-1]==[1]*13
        v=tuple(r4[-3]);w=tuple(-i for i in r4[-2])
        assert v==mask_row(sum(1<<i for i in (2,3,5,7,8,10,11)),True)
        assert w==mask_row(sum(1<<i for i in (2,3,5,7,8,10,12)),True)
        proofs={};satisfying={};indeterminate=[]
        for p in sorted(pending):
            if any(p[:j] in proofs for j in range(len(p)+1)):continue
            R=rows(p);z=prove(R,v,w,len(allrows))
            if z:
                cut=p[:max([0]+[i-len(allrows)+1 for i,a in z['terms']])]
                assert valid(rows(cut),v,w,z)
                proofs={s:cert for s,cert in proofs.items() if not s.startswith(cut)}
                proofs[cut]=z
            else:
                x=interior(R,v,w)
                if x:satisfying[p]=x
                else:indeterminate.append(p)
        covered=sorted(p for p in pending if any(p[:j] in proofs for j in range(len(p)+1)))
        for p in list(satisfying):
            if p in set(covered):del satisfying[p]
        indeterminate=sorted(set(indeterminate)-set(covered))
        assert set(covered)|set(satisfying)|set(indeterminate)==set(pending)
        assert set(covered).isdisjoint(satisfying)
        anchor_masks={q:masks[q] for p in pending for q in (p[:j] for j in range(len(p)))}
        full={'schema':'c00-joint-positive-sector-exclusion-v1','source_commit':ANCHOR,'frozen_sha256':ep.FROZEN_SHA,'source_blobs':blobs,'N4_blob':N4,'N4_arithmetic_replay':report,'N2_lean_sha256':N2_LEAN,'base_rows':allrows,'first_high':v,'second_high':w,'ancestor_masks':anchor_masks,'pending':pending,'nonnegative_sum_certificates':proofs,'covered_pending':covered,'strictly_positive_on_both_relaxed_witnesses':satisfying,'indeterminate':indeterminate}
        # Read the serialized proof back and recompute every integer equality.
        encoded=ep.encode(full);read=json.loads(encoded);a=read['first_high'];b=read['second_high']
        def rr(p):return read['base_rows']+[mask_row(read['ancestor_masks'][p[:i]],c=='1') for i,c in enumerate(p)]
        for p,z in read['nonnegative_sum_certificates'].items():assert valid(rr(p),a,b,z)
        assert read['covered_pending']==sorted(p for p in read['pending'] if any(p[:i] in read['nonnegative_sum_certificates'] for i in range(len(p)+1)))
        for p,(d,x) in read['strictly_positive_on_both_relaxed_witnesses'].items():
            assert d>0 and sum(x)==d and all(dot(r,x)>=0 for r in rr(p)) and min(dot(a,x),dot(b,x))>0
        output=out/'C00-N3-exclusion-3e001100.json.xz';output.write_bytes(lzma.compress(encoded,preset=3))
        summary={'source_commit':ANCHOR,'source_blobs':blobs,'N4_blob':N4,'N4_verified_leaf_coefficients':129857,'frozen_sha256':ep.FROZEN_SHA,'total_pending':len(pending),'covered_pending':len(covered),'certificate_count':len(proofs),'relaxed_positive_intersections':len(satisfying),'unclassified':len(indeterminate),'integer_coefficient_equalities':13*len(proofs),'packet_sha256':hashlib.sha256(output.read_bytes()).hexdigest(),'uncompressed_packet_sha256':hashlib.sha256(encoded).hexdigest()}
        (out/'C00-N3-exclusion-3e001100-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
        print(json.dumps(summary),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output',type=Path);main(ap.parse_args().output)
