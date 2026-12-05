from pathlib import Path
import os,json,hashlib,shutil,subprocess,importlib.util,sys
p=Path('research/math-fleet/workers/w67/hosted-check/wordmaps/driver.py')
spec=importlib.util.spec_from_file_location('wf',p);w=importlib.util.module_from_spec(spec);spec.loader.exec_module(w)
os.environ.update(GITHUB_REPOSITORY=w.REPO,GITHUB_REF=w.BRANCH,GITHUB_SHA=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),GITHUB_RUN_ID='98765',GITHUB_RUN_ATTEMPT='1',GITHUB_OUTPUT=str(Path('wf.output').resolve()))
ctx=w.context()
w.INPUT.mkdir(parents=True,exist_ok=True)
def b(oid):
    return subprocess.check_output(['git','--git-dir=inp.git','cat-file','blob',oid])
for key,req in w.REQ['packets'].items():
    dest=w.INPUT/(key+'.tar.zst');data=b(req['blob']);dest.write_bytes(data)
    assert w.sha(dest)==req['sha256'] and len(data)==req['bytes'] and w.git_blob(data)==req['blob']
    if key!='cache':w.unpack(dest,w.INPUT/key)
w.RUNNER.write_bytes(b(w.REQ['runner']))
t=w.manifest();rows=t['source_modules']
real=importlib.util.spec_from_file_location('runner',w.RUNNER);rr=importlib.util.module_from_spec(real);real.loader.exec_module(rr)
actual_version=w.load(w.BASE/'receipt.json')['lean_version']
allleaves=[r for r in rows if r['imports']==['WordRelabelCorpus'] and not r['name'].startswith('NativeMapsPilot')]
realcache=rr.checked_cache([w.CACHE],actual_version,allleaves)
assert len(realcache)==21 and sum(r['rows'] for r in allleaves if r['name'] in realcache)==672
print('pinned inputs verified; members',len(rows),'true cache',len(realcache),'672 rows')
# Exercise reconciliation against all actual source IDs. These small placeholder payloads
# test packet plumbing; the shell script simulates the last per-stage Lean calls.
(w.INPUT/'sdk/bin').mkdir(parents=True)
lean=w.INPUT/'sdk/bin/lean';lean.write_text("#!/bin/sh\nsed -n \"s/^#print axioms \\(.*\\)/'\\1' depends on axioms: [propext, Classical.choice, Quot.sound]/p\" \"$4\"\n")
lean.chmod(0o755)
w.WORK.mkdir(exist_ok=True)
incoming=Path('incoming');incoming.mkdir()
for scope,count in w.SHARDS.items():
    d=Path('fixture-'+scope);oleans=d/'FleetHelpers';oleans.mkdir(parents=True)
    try: selection=w.targets(scope).split(',')
    except Exception:raise
    source=[r for r in rows if not r['name'].startswith('NativeMapsPilot') and (r['old_vertices']==12)==(scope=='priority')]
    leaves=[r for r in source if r['imports']==['WordRelabelCorpus']]
    expected=[s for s in t['stages'] if (s['n']==13)==(scope=='priority')]
    targets=sorted(selection);canonical={r['name']:r for r in source}
    core={n:{'blob':w.git_blob((w.SOURCE/'FleetHelpers'/(n+'.lean')).read_bytes())} for n in w.CORE}
    allr={**canonical,**core}
    accepted={}
    for n,r in allr.items():
        tmp=oleans/(n+'.olean');tmp.write_bytes(('test payload '+n).encode())
        accepted[n]={'exit':0,'source':r['blob'],'olean':w.sha(tmp)}
    top={**{n:accepted[n] for n in w.CORE},**{r['name']:accepted[r['name']] for r in source if r not in leaves}}
    hashes=[];base={'lean':actual_version,'foundation':w.sha(w.BASE/'receipt.json'),'manifest':w.REQ['manifest_sha256'],'targets':targets,'shards':count}
    for i in range(count):
        names=[r['name'] for r in leaves[i::count]]
        path=d/'evidence'/f'shard-{i}.json'
        w.save(path,{**base,'mode':'leaf','index':i,'completed':names,'compile':{n:accepted[n] for n in [*w.CORE,*names]}})
        hashes.append(w.sha(path))
    audits={f"{s['n']}:{s['edges']}":{'root':s['root'],'rows':s['count'],**({'stdout':"'FleetHelpers."+s['root']+".checked' depends on axioms: [propext, Classical.choice, Quot.sound]\n",'exit':0} if s['root'] else {})} for s in expected}
    info={**base,'scope':scope,'mode':'join','complete_corpus':False,'stage_audits':audits,'kernel_checked_rows':sum(s['count'] for s in expected),'leaf_hashes':{r['name']:accepted[r['name']]['olean'] for r in leaves},'shard_receipt_sha256':sorted(hashes),'compile':top}
    w.save(d/'receipt.json',info)
    w.export_packet(d,scope+'-joined',ctx)
    sha=w.load(w.OUT/'wire.json')['payload_sha256'];os.environ[scope.upper()+'_SHA']=sha;w.OUT.rename(incoming/scope)
    print(scope,'nonoverlapping shards:',[len(leaves[i::count]) for i in range(count)],'rows',info['kernel_checked_rows'])
w.combine(ctx)
out=w.load(w.RESULT/'receipt.json')
assert out['complete_corpus'] and out['kernel_checked_rows']==65736
assert len(out['stage_import_audits'])==len(t['stages'])
print('actual-manifest synthetic-worker end-to-end union:',out['eligible_modules'],out['unique_leaves'],len(out['stage_import_audits']),out['kernel_checked_rows'])
# Wire must fail closed against a foreign run, a bad digest or swapped labels.
p=incoming/'priority'
for label,ct,dig in [('remaining-joined',ctx,os.environ['PRIORITY_SHA']),('priority-joined',{**ctx,'run_id':7},os.environ['PRIORITY_SHA']),('priority-joined',ctx,'0'*64)]:
    try:w.restore(p,Path('must-not-extract'),label,ct,dig)
    except ValueError:pass
    else:raise AssertionError('incorrect receipt accepted')
print('rejected swapped scope, foreign run and altered joined digest')
