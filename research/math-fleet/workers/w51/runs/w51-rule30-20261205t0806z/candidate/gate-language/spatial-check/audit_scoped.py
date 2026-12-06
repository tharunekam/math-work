"""Audit the original scoped hosted ZIP against the worker's immutable Git tree."""
from hashlib import sha1, sha256
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
import tempfile
import zipfile

p=argparse.ArgumentParser()
p.add_argument('archive', type=Path)
p.add_argument('repository', type=Path)
p.add_argument('commit')
p.add_argument('digest')
p.add_argument('run')
p.add_argument('job')
p.add_argument('artifact')
p.add_argument('out',type=Path)
p.add_argument('--partial',action='store_true')
p.add_argument('--subdir',choices=['preflight/','complete/'],default='')
forest=p.add_mutually_exclusive_group()
forest.add_argument('--strict-forest',action='store_true')
forest.add_argument('--refined-forest',action='store_true')
args=p.parse_args()
def git(*argv):
    return subprocess.check_output(['git','-C',str(args.repository),*argv])
def oid(blob):
    return sha1(b'blob '+str(len(blob)).encode()+b'\0'+blob).hexdigest()
assert 'sha256:'+sha256(args.archive.read_bytes()).hexdigest()==args.digest
git('fetch','--depth=1','--no-write-fetch-head','--filter=blob:none','origin',args.commit)
scope='research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/candidate'
objects={}
for line in git('ls-tree','-r',args.commit,scope).decode().splitlines():
    header,name=line.split('\t')
    if name.startswith(tuple(scope+'/'+v+'/' for v in ('gate-language','dense-periods','period11-center','seven-history','western-gap16','center-coverage','center-eight'))):
        leaf=Path(name).name
        if leaf.endswith('.lean'):
            assert leaf not in objects or objects[leaf][0]==header.split()[2]
            objects[leaf]=(header.split()[2],name)
# Reconstruct the generated sources from the immutable generator and inputs.
# Each source in the original ZIP must also match the separately pinned manifest.
generated = {}
forest_stats = None
if args.strict_forest or args.refined_forest:
    assert args.subdir == 'complete/'
    research = scope.rsplit('/', 1)[0] + '/research/black-shield/'
    family = 'refined' if args.refined_forest else 'strict'
    score = 'W51RefinedPairPotential.lean' if args.refined_forest else 'W51StrictPairPotential.lean'
    names = (f'make_{family}_banks.mjs', f'{family}-bank-manifest.json', f'check_{family}_sources.py')
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        for name in names:
            (folder/name).write_bytes(git('show',args.commit+':'+research+name))
        for name in (score,'W51BlackPairDelay.lean'):
            (folder/name).write_bytes(git('show',args.commit+':'+scope+'/seven-history/'+name))
        forest_bytes = subprocess.check_output(['node',folder/names[0],folder/score,
                                                folder/'W51BlackPairDelay.lean',folder])
        (folder/'forest-stats.json').write_bytes(forest_bytes)
        subprocess.run([sys.executable,'-I',folder/names[2],folder/names[1],folder,folder/'forest-stats.json'],check=True)
        forest_stats = json.loads(forest_bytes)
        for target in json.loads((folder/names[1]).read_bytes())['targets']:
            name = target['module']+'.lean'
            data = (folder/name).read_bytes()
            assert len(data)==target['bytes'] and sha256(data).hexdigest()==target['sha256']
            blob = oid(data)
            if name in objects:
                assert objects[name][0] == blob
            else:
                objects[name]=(blob,'regenerated from '+research+names[0])
            generated[target['module']] = {'git_blob':blob,'sha256':target['sha256']}
class ReceiptMembers:
    def __init__(self, archive, prefix):
        self.archive = archive
        self.prefix = prefix

    def read(self, name):
        return self.archive.read(self.prefix + name)

    def namelist(self):
        return [name[len(self.prefix):] for name in self.archive.namelist() if name.startswith(self.prefix)]

with zipfile.ZipFile(args.archive) as original:
    assert original.testzip() is None
    assert len(original.namelist())==len(set(original.namelist()))
    z=ReceiptMembers(original,args.subdir)
    r=json.loads(z.read('partial-receipt.json' if args.partial else 'receipt.json'))
    if args.partial:
        assert 'receipt.json' not in z.namelist() and r.get('complete') is False and r['passed'] is False
    assert r['source_commit']==args.commit and str(r['run'])==args.run and not r['root_proved']
    platforms={'890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235':'x86_64-unknown-linux-gnu',
               '88c45aad985b5d2a8d925fe10bd1296bd35f66f408480ab182d3facccd065a9d':'aarch64-apple-darwin',
               'c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d':'x86_64-w64-windows-gnu'}
    assert r['release_sha256'] in platforms and platforms[r['release_sha256']] in r['lean']
    assert '4.33.1' in r['lean'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in r['lean']
    if args.strict_forest or args.refined_forest:
        assert json.loads(original.read('forest-stats.json')) == forest_stats
        assert set(generated) <= set(r['files']) and len(generated) == (51 if args.refined_forest else 34)
    results={}
    for name,v in r['files'].items():
        source=z.read(name+'.source.lean')
        expected,path=objects[name+'.lean']
        assert oid(source)==expected
        assert sha256(source).hexdigest()==v['source_sha256']
        forbidden=re.search(rb'\b(sorry|admit|axiom|sorryAx|native_decide)\b',source)
        assert forbidden is None
        audit=z.read('compiled/'+name+'.lean')
        prefix=source+b'\n'
        assert audit.startswith(prefix)
        marks=audit[len(prefix):].decode().splitlines()
        decls=[l.removeprefix('#print axioms _root_.') for l in marks]
        assert all(a=='#print axioms _root_.'+b for a,b in zip(marks,decls))
        assert decls==v['exports'] and len(decls)==len(set(decls)) and decls
        assert v['command']==['lean','-j1','--json','-o',name+'.olean',name+'.lean']
        replies={};messages=[];stderr=z.read(name+'.stderr')
        for row in z.read(name+'.stdout').splitlines():
            obj=json.loads(row); pos=obj.get('pos',{})
            if obj.get('severity') in ('error','warning'):messages.append(obj)
            i=pos.get('line',0)-prefix.count(b'\n')-1
            if obj.get('severity')!='information' or pos.get('column')!=0 or not 0<=i<len(decls): continue
            decl=decls[i];data=obj.get('data','')
            if data==f"'{decl}' does not depend on any axioms":
                ax=[]
            else:
                match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data,re.S)
                assert match and match[1]==decl
                ax=[a.strip() for a in match[2].split(',') if a.strip()]
            assert decl not in replies
            replies[decl]=ax
        assert replies==v['axioms'] and messages==v['diagnostics']
        blobname='compiled/'+name+'.olean'
        if blobname in z.namelist():
            compiled=z.read(blobname)
            assert compiled and sha256(compiled).hexdigest()==v['olean_sha256']
        else:
            assert v['olean_sha256'] is None
        green=(v['exit']==0 and not stderr and not messages and set(replies)==set(decls)
               and all(set(ax)<= {'propext','Classical.choice','Quot.sound'} for ax in replies.values())
               and v['olean_sha256'] is not None)
        assert green==v['passed']
        results[name]={'matched_git_source':expected,'path':path,'passed':green,'declarations':len(replies),'exit':v['exit']}
        if name in generated:
            info=results[name]
            info['independently_reconstructed_blob']=info.pop('matched_git_source')
            info['source_sha256']=generated[name]['sha256']
    if not args.partial:
        assert r['passed']==all(a['passed'] for a in results.values())
    independent={}
    tasks=[('common-driver.json','check_driver.py',['W51CommonDriverWitness.lean','W51DriverExtension.lean'],None),
           ('fork-schedule.json','check_fork_schedule.py',['W51PhaseForkIntervals.lean','W51PhaseForkSchedule.lean'],None),
           ('recognition.json','check_recognition.py',['W51PhaseRecognition.lean','W51SpatialDecode.lean'],None),
           ('minimax.json','check_game.py',['W51DenseOnline.lean','W51DenseSharp.lean'],None),
           ('reset.json','check_reset.py',['W51DenseReset.lean'],'W51DenseReset.lean'),
           ('trigger.json','check_trigger.py',['W51DenseReset.lean','W51DenseTrigger.lean'],None),
           ('seven-history.json','check_history.py',['W51SevenCatalogue.lean'],None),
           ('sync.json','check_sync.py',['W51NineWitness.lean','W51EasternSynchronization.lean'],None),
           ('three-data.json','check_witness_data.py',['W51ThreeRows.lean','W51ThreeWitness.lean'],None),
           ('three-deadline.json','all_columns.py',['W51ThreeWitness.lean'],None),
           ('three-last-driver.json','check_last_driver.py',[],None),
           ('black-separated.json','check_separated.py',['W51BlackSeparated.lean','W51BlackBurstWitness.lean'],None)]
    for filename,script,sources,argument in tasks:
        if filename not in z.namelist():
            continue
        numerical=json.loads(z.read(filename))
        with tempfile.TemporaryDirectory() as tmp:
            folder=Path(tmp)
            for name in sources:
                expected,path=objects[name]
                raw=git('show',args.commit+':'+path)
                assert oid(raw)==expected
                if name[:-5]+'.source.lean' in z.namelist():
                    assert z.read(name[:-5]+'.source.lean')==raw
                (folder/name).write_bytes(raw)
            collection='gate-language' if script in ('check_recognition.py','check_fork_schedule.py') else 'seven-history' if script in ('check_history.py','check_sync.py','check_witness_data.py','all_columns.py','check_last_driver.py','check_driver.py') else 'dense-periods'
            (folder/script).write_bytes(git('show',args.commit+':'+scope+'/'+collection+'/'+script))
            fresh=json.loads(subprocess.check_output([sys.executable,folder/script,*(['--verify-banks',folder] if script=='all_columns.py' else [] if script=='check_last_driver.py' else ['--verify',folder/argument if argument else folder])]))
            assert fresh==numerical
            independent[filename]=fresh
    if 'pair-delay.json' in z.namelist():
        with tempfile.TemporaryDirectory() as temporary:
            folder=Path(temporary)
            for name in ('check_pair_delay.py','W51BlackPairDelay.lean'):
                path=scope+'/seven-history/'+name
                raw=git('show',args.commit+':'+path)
                assert oid(raw)==git('rev-parse',args.commit+':'+path).decode().strip()
                if name.endswith('.lean'):
                    assert raw==z.read('W51BlackPairDelay.source.lean')
                (folder/name).write_bytes(raw)
            fresh=json.loads(subprocess.check_output([sys.executable,folder/'check_pair_delay.py',
                                                     folder/'W51BlackPairDelay.lean']))
            assert fresh==json.loads(z.read('pair-delay.json'))
            independent['pair-delay.json']=fresh
    if 'black-wave.json' in z.namelist():
        with tempfile.TemporaryDirectory() as temporary:
            script=Path(temporary)/'check_wave.py'
            p=scope+'/seven-history/check_wave.py'
            data=git('show',args.commit+':'+p)
            assert oid(data)==git('rev-parse',args.commit+':'+p).decode().strip()
            script.write_bytes(data)
            fresh=json.loads(subprocess.check_output([sys.executable,script]))
            assert fresh==json.loads(z.read('black-wave.json'))
            independent['black-wave.json']=fresh
    if 'black-shield.json' in z.namelist():
        with tempfile.TemporaryDirectory() as temporary:
            folder=Path(temporary)
            for name in ('check_shield.py','W51ShieldTable.lean'):
                p=scope+'/seven-history/'+name
                data=git('show',args.commit+':'+p)
                assert oid(data)==git('rev-parse',args.commit+':'+p).decode().strip()
                (folder/name).write_bytes(data)
            fresh=json.loads(subprocess.check_output([sys.executable,folder/'check_shield.py',folder/'W51ShieldTable.lean']))
            assert fresh==json.loads(z.read('black-shield.json'))
            independent['black-shield.json']=fresh
    if 'short-memory.json' in z.namelist():
        original=json.loads(z.read('short-memory.json'))
        location='research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/short-memory/'
        with tempfile.TemporaryDirectory() as temporary:
            folder=Path(temporary)
            for filename in ('audit.py','physical-points.json'):
                raw=git('show',args.commit+':'+location+filename)
                assert oid(raw)==git('rev-parse',args.commit+':'+location+filename).decode().strip()
                (folder/filename).write_bytes(raw)
            fresh=json.loads(subprocess.check_output([sys.executable,folder/'audit.py']))
            assert fresh==original
            independent['short-memory.json']=fresh
    if 'eight-center.json' in z.namelist():
        numerical=json.loads(z.read('eight-center.json'))
        with tempfile.TemporaryDirectory() as temporary:
            parent=Path(temporary)
            for collection,name in [('center-eight','verify.py'),('center-eight','W51CenterEightData.lean'),('center-coverage','W51CoverageChain.lean')]:
                p=scope+'/'+collection+'/'+name
                data=git('show',args.commit+':'+p)
                assert oid(data)==git('rev-parse',args.commit+':'+p).decode().strip()
                dest=parent/collection/name
                dest.parent.mkdir(exist_ok=True)
                dest.write_bytes(data)
            fresh=json.loads(subprocess.check_output([sys.executable,parent/'center-eight/verify.py',parent/'center-eight']))
            assert fresh==numerical
            independent['eight-center.json']=fresh
    if 'nine-diamond.json' in z.namelist():
        numeric=json.loads(z.read('nine-diamond.json'))
        records='research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/short-memory/center-first-ages.json'
        with tempfile.TemporaryDirectory() as temporary:
            dest=Path(temporary)
            material=[(scope+'/seven-history/'+n,n) for n in ('check_diamond.py','W51DiamondTrialExpand.lean','W51DiamondTrialShrink.lean','W51DiamondTrialEnd.lean')]
            for p,n in material+[(records,'ages.json')]:
                data=git('show',args.commit+':'+p)
                assert oid(data)==git('rev-parse',args.commit+':'+p).decode().strip()
                (dest/n).write_bytes(data)
            fresh=json.loads(subprocess.check_output([sys.executable,dest/'check_diamond.py',dest,dest/'ages.json']))
            assert fresh==numeric
            independent['nine-diamond.json']=fresh
record={'run':int(args.run),'job':int(args.job),'artifact':int(args.artifact),'digest':args.digest,'bytes':args.archive.stat().st_size,
        'source_commit':args.commit,'source_tree':git('rev-parse',args.commit+'^{tree}').decode().strip(),
        'version':r['lean'],'modules':results,'passed':r['passed'],'root_proved':False,'independent_numerical':independent}
if args.strict_forest or args.refined_forest:
    record['independently_regenerated_sources']=generated
    record['finite_forest']={'families':len(forest_stats),'leaves':sum(f['leaves'] for f in forest_stats),
                             'fragments':sum(f['pieces'] for f in forest_stats)}
if args.partial:
    record['complete']=False
args.out.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'passed':r['passed'],'clean_modules':sum(a['passed'] for a in results.values()),
 'verified_exports':sum(a['declarations'] for a in results.values() if a['passed']),'total':len(results)}))
