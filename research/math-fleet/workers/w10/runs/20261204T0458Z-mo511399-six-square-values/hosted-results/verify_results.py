"""Independently validate the 24 already-downloaded research artifacts and the two earlier pilots."""
from pathlib import Path
from collections import Counter,defaultdict
import hashlib,json,math,re,zipfile
P=Path(__file__).resolve().parent
M=json.loads((P.parent/'allgens-ci/inputs.json').read_text());R=json.loads((P/'artifact-receipts.json').read_text())
COMMIT='44c5c3f373b31c91e7645ffc4e16ac3cf99c0818';RUN='47275013988';ATTEMPT='1';SOURCE='6fedd3ab463a70e52061ebc0b04832ad19fd2e01';sha=lambda a:hashlib.sha256(a).hexdigest()
assert M['commit']==SOURCE and len(R)==24 and len({r['id'] for r in R})==24
per_name={r['name']:r for r in R};assert set(per_name)=={f'mo511399-allgens-{i}-1' for i in range(24)}
expected={b['start']:b for b in M['remaining']};assert set(expected)==set(range(20000,500000,10000))
totals=Counter();hosted=Counter();pilot=Counter();seen={};models=defaultdict(set);sources=defaultdict(set);verified=0;model_rechecks=0;size=0;artifacts=[]

def check(j,base,prior,which):
    global verified,model_rechecks
    assert j['source_commit']==SOURCE and j['mode']=='9-2-240' and j['minimum']==4
    pred=f'allgens/allgens.{base:05d}-{base+9999:05d}';assert j['file']==pred==prior['file'] and j['git_blob']==prior['git_blob'];assert re.fullmatch('[0-9a-f]{64}',j['content_sha256'])
    c=j['counts'];assert all(isinstance(v,int) and v>=0 for v in c.values());assert c.get('capped',0)==0 and c['charts']==2*c['full_torsion_rank_eligible'];assert sum(v for k,v in c.items() if k.startswith('rank_'))==c['full_torsion_rank_eligible']
    totals.update(c);which.update(c);assert base not in seen;seen[base]={'start':base,'file':pred,'git_blob':j['git_blob'],'data_sha256':j['content_sha256'],'raw_rows':c['raw_rows']}
    examples=defaultdict(set)
    for label,abc,xs in j.get('examples',[]):
        assert re.fullmatch(r'\d+[a-z]+\d+',label);examples[tuple(abc)].add(label)
        for x in xs:
            n=math.prod(a*x+1 for a in abc);assert x>0 and math.isqrt(n)**2==n
    for item in j['found']:
        abc=tuple(item['coeffs']);xs=item['x'];assert len(abc)==3 and 0<abc[0]<abc[1]<abc[2] and xs==sorted(set(xs)) and len(xs)>=4
        yy=[]
        for x in xs:
            n=math.prod(a*x+1 for a in abc);y=math.isqrt(n);assert x>0 and y*y==n;yy.append(y);verified+=1
        if which is hosted:assert yy==item['square_roots']
        models[abc].update(xs);sources[abc].update(examples.get(abc,set()));model_rechecks+=1

for i in range(24):
    name=f'mo511399-allgens-{i}-1';meta=per_name[name];assert meta['head']==COMMIT and str(meta['run'])==RUN
    folder=P/name;zbytes=(folder/'artifact.zip').read_bytes();digest=sha(zbytes);size+=len(zbytes);assert digest==meta['download_sha256'] and meta['digest']=='sha256:'+digest and meta['size']==len(zbytes)
    starts=(20000+20000*i,30000+20000*i);files=['shard.json',*[f'bin-{b}.json' for b in starts]]
    with zipfile.ZipFile(folder/'artifact.zip') as z:
        assert sorted(z.namelist())==sorted(files) and z.testzip() is None
        for n in files:assert z.read(n)==(folder/n).read_bytes()
    summary=json.loads((folder/'shard.json').read_text());assert summary['shard']==i and summary['status']=='bounded_complete' and summary['workflow_commit']==COMMIT and summary['run_id']==RUN and summary['run_attempt']==ATTEMPT and summary['source_commit']==SOURCE
    assert [b['start'] for b in summary['bins']]==list(starts)
    for b in summary['bins']:
        base=b['start'];data=(folder/f'bin-{base}.json').read_bytes();assert b['sha256']==sha(data) and b['result_bytes']==len(data) and b['status']=='bounded_complete';j=json.loads(data);assert j['workflow_commit']==COMMIT and j['run_id']==RUN and j['run_attempt']==ATTEMPT and j['complete_for_bounded_search'] is True and 0<j['source_bytes']<=33554432
        check(j,base,expected[base],hosted);seen[base].update(result_sha256=sha(data),origin='hosted')
    artifacts.append({'shard':i,'id':meta['id'],'sha256':digest,'bytes':len(zbytes)})
for base,j in zip((0,10000),M['completed_locally'],strict=True):
    name=j['file'].split('/')[1]+'-9-2-2404.json';path=P.parent/'independent-route/cremona-bins'/name;data=path.read_bytes();assert json.loads(data)==j;check(j,base,j,pilot);seen[base].update(result_sha256=sha(data),origin='local_pilot')
assert sorted(seen)==list(range(0,500000,10000))
lookup={p['file'].replace('intpts','allgens'):p['git_blob'] for p in json.loads((P.parent/'independent-route/cremona-intpts-summary.json').read_text())['bins']};assert {s['file'] for s in seen.values()}==set(lookup)
rows=[{'coeffs':list(abc),'x':sorted(xs),'square_roots':[math.isqrt(math.prod(a*x+1 for a in abc)) for x in sorted(xs)],'cremona_labels':sorted(sources[abc])} for abc,xs in sorted(models.items())]
result={'status':'all 24 hosted shards and all 48 hosted bins validated; combined with two independently identified local pilots','scope':'Finite L1<=9 search of the tabulated group generators on rank>=2 models with full rational two-torsion. Selected torsion orbits have at least one coordinate with numerator and denominator <=240 bits. All selected orbits filled completely. Every surviving rational-gcd bound searched, no omitted large gcds. This does not exclude other points or coefficient triples.','run_id':RUN,'run_attempt':ATTEMPT,'workflow_commit':COMMIT,'source_commit':SOURCE,'hosted_counts':dict(hosted),'local_pilot_counts':dict(pilot),'combined_counts':dict(totals),'artifacts':artifacts,'total_artifact_bytes':size,'bins':[seen[k] for k in sorted(seen)],'independently_rechecked_model_records':model_rechecks,'independently_rechecked_square_values':verified,'models':rows,'max_witness_count':max((len(x['x']) for x in rows),default=0),'six_present':any(len(x['x'])>=6 for x in rows),'verification_script_sha256':sha(Path(__file__).read_bytes()),'download_receipt_sha256':sha((P/'artifact-receipts.json').read_bytes())}
(P/'verified-summary.json').write_text(json.dumps(result,indent=2)+'\n');print('zip bytes',size,'bins',len(seen),'combined',dict(totals),'verified',verified,'models',rows)
