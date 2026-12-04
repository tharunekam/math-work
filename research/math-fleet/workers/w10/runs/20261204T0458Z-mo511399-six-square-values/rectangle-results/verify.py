"""Independently bind the four hosted rectangle archives and recheck every retained input."""
import hashlib,json,math,re,zipfile
from collections import Counter
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SRC=ROOT.parent/'rectangle-ci'
ARCHIVE=ROOT.parent/'independent-route'
RUN=47277702289
COMMIT='133e8c783458d0bd2ab064ba702c2afaaae09a7e'
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_text())
def check_root(abc,x,y=None):
    v=math.prod(a*x+1 for a in abc);s=math.isqrt(v)
    assert x>0 and s*s==v and (y is None or y==s)
    return s
manifest=SRC/'CODE.SHA256'
assert sha(manifest.read_bytes())=='7f9d2fc0fafe982efd30a7332fd24bce1171e3cfa68713c75a3483c0c7d5a1b1'
assert sha((SRC/'w10-mo511399-rectangle.yml').read_bytes())=='c6290f11dc5c55406e534ba598d7ed2649fe82976cd061b5cb6241acd94b0c76'
hashes={}
for row in manifest.read_text().splitlines():
    h,name=row.split();assert h==sha((SRC/name).read_bytes());hashes[name]=h
cfg=read(SRC/'domain.json');pool=ARCHIVE/'seed-pool-union.txt'
assert sha(pool.read_bytes())==cfg['old_pool_sha256']
for rel,h in cfg['known_seed_source_sha256'].items():assert sha((ARCHIVE/rel).read_bytes())==h
dom=set(range(4097,16385));old=set(map(int,pool.read_text().split()))
ex=set(map(int,(SRC/'exclude.txt').read_text().split()));assert dom&old==ex and len(ex)==390
xs=sorted(dom-ex);assert len(xs)==11898
known={}
for row in (SRC/'known.tsv').read_text().splitlines():
    a,b,c,k,*points=map(int,row.split());abc=(a,b,c)
    assert 0<a<b<c<=8192 and math.gcd(*abc)==1 and abc not in known and k==len(set(points))>=3
    for x in points:check_root(abc,x)
    known[abc]=set(points)
assert len(known)==606
receipts=read(ROOT/'artifact-receipts.json');assert len(receipts)==4 and len({r['id'] for r in receipts})==4
sums=Counter();ranges=[];models=[];seen=set();shards=[]
for receipt in sorted(receipts,key=lambda r:r['name']):
    i=int(re.fullmatch(r'mo511399-rectangle-([0-3])-1',receipt['name']).group(1))
    assert i==len(shards) and receipt['run']==RUN and receipt['head']==COMMIT
    directory=ROOT/receipt['name'];z=directory/'artifact.zip';digest=sha(z.read_bytes())
    assert receipt['size']==z.stat().st_size and 'sha256:'+digest==receipt['digest'] and digest==receipt['download_sha256']
    with zipfile.ZipFile(z) as zz:
        assert zz.testzip() is None and sorted(zz.namelist())==['native-stats.txt','shard.json','verified-models.json']
        for name in zz.namelist():assert zz.read(name)==(directory/name).read_bytes()
    s=read(directory/'shard.json')
    assert (s['shard'],s['workflow_commit'],s['run_id'],s['run_attempt'])==(i,COMMIT,str(RUN),'1')
    assert (s['domain_sha256'],s['known_sha256'],s['exclude_sha256'])==(hashes['domain.json'],hashes['known.tsv'],hashes['exclude.txt'])
    assert s['model_sha256']==sha((directory/'verified-models.json').read_bytes()) and s['native_stats_sha256']==sha((directory/'native-stats.txt').read_bytes())
    raw=dict(kv.split('=',1) for kv in (directory/'native-stats.txt').read_text().split())
    assert s['stats']==raw and raw['status']==s['status']=='bounded_complete' and float(raw['seconds'])>0
    lo,hi=s['a_min'],s['a_max'];ranges+=list(range(lo,hi+1))
    declared=cfg['shards'][i];assert (lo,hi)==(declared['a_min'],declared['a_max'])
    expected=sum(8191-a for a in range(lo,hi+1))*len(xs)
    assert int(raw['probes'])==s['planned_pair_probes']==declared['planned_pair_probes']==expected
    assert int(raw['processed'])==int(raw['input_count'])==len(xs) and int(raw['last_x'])==xs[-1]==16384
    rows=read(directory/'verified-models.json')
    assert s['verified_model_count']==len(rows) and s['max_witness_count']==max([len(r['all_inputs']) for r in rows],default=0)
    for row in rows:
        a,b,c=row['coeffs'];abc=(a,b,c)
        assert lo<=a<=hi and a<b<c<=8192 and math.gcd(*abc)==1 and abc not in seen;seen.add(abc)
        pts=row['all_inputs'];before=set(row['old_inputs']);extra=set(row['new_inputs'])
        assert before==known.get(abc,set()) and extra<=set(xs) and pts==sorted(before|extra) and before.isdisjoint(extra)
        assert len(extra)>=(1 if before else 3) and len(row['roots'])==len(pts)
        assert [check_root(abc,x,y) for x,y in zip(pts,row['roots'])]==row['roots'];models.append(row)
    for key in ['probes','parity_survivors','exact_primitive_hits','distinct_unseeded','seeded_gains']:sums[key]+=int(raw[key])
    shards.append({'shard':i,'artifact_id':receipt['id'],'zip_sha256':digest,'a':[lo,hi],'completed_inputs':len(xs),'probes':expected,'native_seconds':float(raw['seconds'])})
assert ranges==list(range(1,8191)) and sums['probes']==math.comb(8191,2)*len(xs)
assert len(models)==1 and models[0]['coeffs']==[1,280,2241] and models[0]['all_inputs']==[3,7,69,11773]
prior=ROOT.parent/'elliptic-search/new-complement-cf60/1_280_2241.json'
proof=read(prior)
assert proof['triple']==models[0]['coeffs'] and proof['all_positive']==models[0]['all_inputs'] and int(proof['bounded_x'])==10**60
summary={'target':'mo-511399','run':RUN,'commit':COMMIT,'run_attempt':1,'archives':4,'bytes':sum(r['size'] for r in receipts),'zip_members_rehashed_against_unpacked':12,'source_manifest_sha256':sha(manifest.read_bytes()),'domain_sha256':hashes['domain.json'],'input_count':len(xs),'input_interval':[4097,16384],'old_pool_exclusions':len(ex),'coefficient_scope':'Primitive integer 1 <= a < b < c <= 8192. The sole retained augmented seed had three earlier inputs. Unseeded triples were retained only after three new inputs.','known_triples':len(known),'known_inputs_rechecked':sum(map(len,known.values())),'shards':shards,'aggregate':dict(sums),'retained':models,'unseeded_triples_with_three_new_hits':0,'already_recovered_by_independent_cf':{'path':'elliptic-search/new-complement-cf60/1_280_2241.json','sha256':sha(prior.read_bytes())},'six_observed':False,'scope_note':'All four shards completed the declared finite inputs. Lower-hit unseeded models outside this window can still have additional inputs. The existence question remains open.'}
print(json.dumps(summary,indent=2))
