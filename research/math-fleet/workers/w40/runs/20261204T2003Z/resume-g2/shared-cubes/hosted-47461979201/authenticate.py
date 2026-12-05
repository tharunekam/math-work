"""Verify this run's artifacts against independent failed-literal witnesses and extract checked modules."""
import argparse
from hashlib import sha256
import io
import json
import lzma
from pathlib import Path
import re
import tarfile
import zipfile
p=argparse.ArgumentParser(description=__doc__)
for key in ['packet','archives','objects','out']:p.add_argument(key,type=Path)
a=p.parse_args();data=a.packet/'shared-cubes';a.objects.mkdir(exist_ok=True,parents=True);a.out.mkdir(exist_ok=True,parents=True)
artifacts=json.loads((a.archives/'metadata.json').read_bytes());assert len(artifacts)==33
raw=lzma.decompress((data/'1550-pairs/proofs.json.xz').read_bytes());h=lambda b:sha256(b).hexdigest()
assert h(raw)=='4ef02d18452d8bae9100a318060d912d5b3b0fd91c032326580a750d51018920'
witness=json.loads(raw);sizes=json.loads((data/'1550-pairs/sizes.json').read_bytes())
prior={c['i'] for c in json.loads((a.packet/'occurrence-queue/next-boards/combined-manifest.json').read_bytes())}
selection=sorted(((int(l[1:]),n) for l,n,k in sizes if k and int(l[1:]) not in prior),key=lambda r:(-r[1],r[0]))
assert len(selection)==503
version='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
base_sha='1dacd02442c116a694f8821468fa05d586021665b2214224a55eedc9a6f9bfc5'
base_obj='202e6466c930ecc7545d2d477062e690874e63356f2d0a11a990bb8651aed4e3'
want=lambda ids:'['+','.join(map(str,ids))+']'
def certificate(i):
    ops=[];pending=[]
    for tag,lit,*ids in witness['P'+str(i)]:
        if tag=='F':
            if pending:ops.append('.units '+want(pending));pending=[]
            ops.append('.forced '+str(2*(abs(lit)-1)+int(lit>0))+' '+want(ids))
        elif tag=='X':pending.append(lit)
        else:pending.extend(ids)
    if pending:ops.append('.units '+want(pending))
    return 'def ops : List Operation := ['+','.join(ops)+']'
records={};archive_details=[];sources={};receipts={};index=None
for m in artifacts:
    assert m['workflow_run']['id']==47461979201 and m['workflow_run']['head_sha']=='2c4e01c118d63aaf4c8c1833925e6b5b485f421e'
    assert m['workflow_run']['head_branch']=='research/math-fleet/w40'
    final=m['name']=='w40-probe-geometric-index'
    zfile=a.archives/('index.zip' if final else str(m['id'])+'.zip')
    assert m['size_in_bytes']==zfile.stat().st_size and m['digest']=='sha256:'+h(zfile.read_bytes())
    with zipfile.ZipFile(zfile) as z:
        if final:
            assert z.namelist()==['verified.json'];index=json.loads(z.read('verified.json'))
            (a.out/'verified.json').write_bytes(z.read('verified.json'));continue
        part=int(m['name'].removeprefix('w40-probe-geometric-'))
        datafile=z.read('partition.json');d=json.loads(datafile)
        assert d['partition']==part and d['parts']==32 and not d['failures'] and d['version']==version
        assert d['witness_sha256']==h(raw)
        assert d['base_source']==base_sha==h(z.read('ProbeBase.lean'))
        assert d['base_object']==base_obj==h(z.read('ProbeBase.olean'))
        if 'ProbeBase.lean' not in sources:
            sources['ProbeBase.lean']=z.read('ProbeBase.lean');(a.objects/'ProbeBase.olean').write_bytes(z.read('ProbeBase.olean'))
            receipts['ProbeBase.json']=z.read('ProbeBase.json')
        planned=[i for i,_ in selection[part::32]]
        assert d['planned']==planned and d['verified']==['Probe'+str(i) for i in planned]
        total=0
        for i in planned:
            name='Probe'+str(i);rec=z.read(name+'.json');source=z.read(name+'.lean');obj=z.read(name+'.olean');meta=json.loads(rec)
            assert i not in records and meta['source_sha256']==h(source) and meta['olean_sha256']==h(obj)
            assert meta['module']==name and meta['version']==version and meta['exit']==0 and not meta['stderr']
            assert meta['command'][1:]==['-j1','-DElab.async=false','-s','131072','-o',name+'.olean',name+'.lean']
            assert meta['stdout'].strip()==f"'W40{name}.target' depends on axioms: [propext, Classical.choice, Quot.sound]"
            lines=source.decode().splitlines()
            assert certificate(i) in lines and 'import ProbeBase'==lines[0]
            assert f'abbrev p := cube (left (record {i}))' in lines and f'abbrev q := cube (right (record {i}))' in lines
            assert 'theorem target {h : Coloring} (a : Holds h p) (b : Holds (mirror h) q) : Target h := geometric closed.down a b' in lines
            records[i]={'source':h(source),'object':h(obj),'seconds':meta['seconds'],'partition':part}
            total+=meta['seconds'];sources[name+'.lean']=source;receipts[name+'.json']=rec;(a.objects/(name+'.olean')).write_bytes(obj)
        assert abs(total-d['kernel_seconds'])<1e-5;receipts[f'partitions/{part}.json']=datafile
        archive_details.append({'partition':part,'id':m['id'],'size_bytes':m['size_in_bytes'],'sha256':m['digest'][7:],'verified':len(planned)})
assert len(records)==503 and len(archive_details)==32 and index['count']==503 and index['base_source']==base_sha
assert index['cases']=={str(i):r['source'] for i,r in records.items()}
total=sum(r['seconds'] for r in records.values());assert abs(total-index['kernel_seconds'])<1e-5
def bundle(name,files):
    b=io.BytesIO()
    with tarfile.open(fileobj=b,mode='w',format=tarfile.USTAR_FORMAT) as tar:
        for feature,body in sorted(files.items()):
            f=tarfile.TarInfo(feature);f.size=len(body);f.mode=0o644;tar.addfile(f,io.BytesIO(body))
    bs=lzma.compress(b.getvalue(),preset=7);(a.out/name).write_bytes(bs);return {'sha256':h(bs),'bytes':len(bs),'members':len(files)}
summary={'run':47461979201,'commit':'2c4e01c118d63aaf4c8c1833925e6b5b485f421e','branch':'research/math-fleet/w40','url':'https://github.com/tharunekam/math-work/actions/runs/47461979201','conclusion':'success','verified_cases':len(records),'total_kernel_seconds':round(total,3),'largest_kernel_seconds':max(r['seconds'] for r in records.values()),'version':version,'base_source':base_sha,'base_object':base_obj,'witness_sha256':h(raw),'case_sources':bundle('sources.tar.xz',sources),'case_receipts':bundle('receipts.tar.xz',receipts),'index':next({'id':m['id'],'digest':m['digest'],'bytes':m['size_in_bytes']} for m in artifacts if m['name']=='w40-probe-geometric-index'),'partitions':sorted(archive_details,key=lambda r:r['partition'])}
(a.out/'verified-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print('Verified',len(records),'geometric proofs',round(total,3),'seconds',summary['case_sources'],summary['case_receipts'])
