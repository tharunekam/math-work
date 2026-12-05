"""Cross-check signed cells and conditional short triples against the original Python native host catalogue."""
from __future__ import annotations
import argparse
import base64
from collections import Counter, defaultdict
import hashlib
from itertools import combinations
import json
from pathlib import Path
import runpy
import tempfile
import zlib

V = 2187
def read(p):return json.loads(Path(p).read_bytes())
def need(test,message):
    if not test:raise ValueError(message)
def packed(x):return json.dumps(x,separators=(',',':'),sort_keys=True).encode()
def blob(j):return zlib.decompress(base64.b64decode(j['bitmask_zlib_base64'],validate=True))
def tri_add(x,y):return (x+y)%3 if x<3 and y<3 else (x+y)%3+3*tri_add(x//3,y//3)
small=[[tri_add(x,y) for y in range(81)]for x in range(81)]
def add(x,y):return small[x%81][y%81]+81*small[x//81][y//81]
neg=[add(x,x)for x in range(V)]
def sub(x,y):return add(x,neg[y])
def proj(x):return min(x,neg[x])
def arms(r,t):
    pts=(0,r,sub(t,r))
    return tuple(sorted({proj(sub(x,y)) for x,y in combinations(pts,2)}))
def val(b,pos):return (b[pos//8]>>(pos%8))&1

def build_files(pos):
    d=pos/'short-domain';native=pos/'nonvector-plane-1'/'native-pair-census';g=pos/'template-bank'/'joint-independent'/'global-cap'
    stage=bytearray((V*V+7)//8)
    def merge(b):
        assert len(stage)==len(b)
        for i,v in enumerate(b):stage[i]|=v
    def insert(r,t):
        k=V*r+t
        need(not val(stage,k),'Unexpected overlapping new cell')
        stage[k>>3]|=1<<(k%8)
    for n in ('nonvector','bose','pencil','symmetric','implication','conditional'):
        merge(blob(read(d/(n+'-forbidden-sums.json'))))
    merge(blob(read(d/'signed-singleton-union.json')))
    for a in [750,778,806]:insert(a,28)
    b=base64.b64decode(read(g/'p1-pairs-versus-six-packings.json')['packed_orbit_representatives'],validate=True)
    for i in range(0,len(b),3):
        r,t=b[i]*16+(b[i+1]>>4),(b[i+1]&15)*256+b[i+2]
        for a in arms(r,t):insert(a,t)
    for a in arms(901,709):insert(a,709)
    merge(blob(read(d/'post-p1-class-orbits.json')))
    primary=read(native/'native-intersections.json')
    for r,t in primary['unique_new_forbidden_orbits']:
        for a in arms(r,t):insert(a,t)
    for t in read(native/'pencil-41'/'census.json')['new_obstructions']:
        for a in arms(41,t):insert(a,t)
    prior = bytes(stage)
    merge(blob(read(d/'post-p1-affine-orbits.json')))
    need(hashlib.sha256(prior).hexdigest()=='1aaf27fb272b772b479fc5b18fcffb752bd8a9e83fdd4a5511755e7443f22c27','Prior mask digest')
    need(hashlib.sha256(stage).hexdigest()=='2daf59bafd0e72a56f964f019ea6955986e2851dd962d56aa9b4571dbbbd45d2','Latest mask digest')
    arrows=defaultdict(set)
    for row in primary['certificates']:
        if row['end'] is not None:continue
        r,t=row['d'],row['t']
        for q,u in row['newFacts']:
            for a in arms(r,t):arrows[(a,t)].add((min(arms(q,u)),u))
    return prior,stage,arrows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('pos','canonical','masks','out'):p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--follow',type=Path);a=p.parse_args();old,latest,arrows=build_files(a.pos)
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'));model=driver['make_base'](323)
    with tempfile.TemporaryDirectory()as tmp:
        f=Path(tmp)/'base.json';f.write_bytes(packed(model));geo,options=driver['options_after'](f,[])
    pg=[sum(d*3**(6-i)for i,d in enumerate(v))for v in geo['PG']]
    bare={1:0}
    for tri in model['long_orbit_seeds']:
        pts=[sum(c*3**(6-k)for k,c in enumerate(x))for x in tri];t=add(pts[0],add(pts[1],pts[2]))
        for x,y in combinations(pts,2):bare[proj(sub(x,y))]=t
    need(len(bare)==109,'Wrong positive base')
    forward=read(a.masks);proofs=[];metric=Counter();ids=[];follow=[]
    for support,opts in sorted(options.items()):
        holder=forward['per_support'][support]
        masks={k:zlib.decompress(base64.b64decode(v,validate=True))for k,v in holder['bitmaps'].items()}
        h=pg[geo['holes'][support]]
        for z,(_,smask,_,vix,aix) in enumerate(sorted(opts,key=lambda el:el[3:])):
            v,r=pg[vix],pg[aix];short=tuple(pg[j]for j in geo['names'](smask));need(len(short)==4,'Host short count')
            for pair_sign,sv in ((0,v),(1,neg[v])):
                for a_sign,sa in ((0,r),(1,neg[r])):
                    j=4*z+2*a_sign+pair_sign;sid=j+1
                    facts=tuple([(x,0) for x in short]+[(x,sa) for x in arms(h,sa)]+[(x,sv) for x in arms(r,sv)])
                    assigned=dict(facts);need(len(assigned)==10,'Incomplete native table');assigned={**bare,**assigned}
                    hit0=any(val(old,x*V+t)for x,t in facts);hit1=any(val(latest,x*V+t)for x,t in facts)
                    need(bool(val(masks['raw_direct396842'],j))==hit0 and bool(val(masks['raw_direct397544'],j))==hit1,'Raw mask mismatch')
                    metric['native']+=1;metric['raw396842']+=hit0;metric['raw397544']+=hit1
                    todo=list(facts);used=set();forced=set();reasons=[];active=False;shortset={1,*short}
                    for source in todo:
                        for consequent in arrows[source]:
                            active=True;rule=(source,consequent)
                            if rule in used:continue
                            used.add(rule);b,u=consequent
                            if all(assigned.get(x)==u for x in arms(b,u)):continue
                            if u:
                                for arm in arms(b,u):
                                    need(assigned.get(arm,u)==u and not val(latest,arm*V+u),'Nonzero implication conflict')
                                    assigned[arm]=u;todo.append((arm,u))
                                need(assigned.get(proj(u))!=0,'Nonzero implication hole is short')
                                forced.add((b,u));continue
                            if b in shortset:continue
                            need(assigned.get(b,0)==0,'Additional native signed sum conflict')
                            need(not val(latest,b*V),'Unexpected globally forbidden implication')
                            for x,y in combinations(sorted(shortset),2):
                                if b in (proj(add(x,y)),proj(sub(x,y))):
                                    reasons.append({'antecedent':source,'implied_short':b,'collinear':sorted((x,y,b))})
                            if not reasons:shortset.add(b);assigned[b]=0;todo.append((b,0));forced.add((b,0))
                    conflict=bool(reasons)
                    need(bool(val(masks['raw_implication_active'],j))==active,'Active subset differs')
                    need(bool(val(masks['raw_implication_logical_conflict'],j))==conflict,'Conflict subset differs')
                    cached=bool(val(masks['prior_394577_eligible'],j))
                    need(bool(val(masks['final396842'],j))==(cached and not hit0 and not conflict),'396842 survivor bitmap')
                    need(bool(val(masks['final397544'],j))==(cached and not hit1 and not conflict),'397544 survivor bitmap')
                    if val(masks['final397544'],j) and forced:
                        H=sorted(set(short)|set(arms(h,sa))|set(arms(r,sv))|set(arms(pg[geo['holes'][support]],0))|{pg[k]for k in geo['names'](geo['Gs'][support])})
                        need(len(H)==13,'wrong native vector plane')
                        follow.append({'support':support,'signed_id':sid,'projective_host':H,'new_native_facts':facts,'forced_signed_orbits':sorted(forced)})
                    if active:metric['triggered']+=1
                    if forced:metric['learns_signed_orbit']+=1
                    if conflict:
                        ids.append([support,sid])
                        proofs.append({'support':support,'signed_id':sid,'v':v,'a':r,'sign_a':a_sign,'sign_v':pair_sign,'assigned_short_directions':short,'previously_eligible':cached,'obstruction':reasons})
                        metric['cap_conflicts']+=1;metric['eligible_cap_conflicts']+=cached
    need(metric['native']==167076 and metric['cap_conflicts']==32 and metric['eligible_cap_conflicts']==24,'Physical census count')
    out={'sample':323,'official_driver_base':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce','full_orientation_replay':dict(metric),'all_32_physical_cap_conflicts':proofs,
         'source_masks_sha256':hashlib.sha256(a.masks.read_bytes()).hexdigest(),'ambient_solution':False}
    a.out.write_bytes(packed(out)+b'\n');
    if a.follow:a.follow.write_bytes(packed({'bare':sorted(bare.items()),'follow':follow})+b'\n')
    print(json.dumps(metric,sort_keys=True))
if __name__=='__main__':main()
