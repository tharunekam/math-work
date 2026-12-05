"""Preserve precisely specified original subproofs and check the remaining disjoint signed siblings."""
from pathlib import Path
import gzip,hashlib,json,resource,subprocess,sys,tempfile,os
here=Path(__file__).resolve().parent;hitting=here.parent.parent
sys.path.insert(0,str(hitting/'direct-1200-1800'))
from original_ap_replay import verifier
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
plan=json.loads((here/'scope.json').read_bytes());part=int(sys.argv[1]);assert 0<=part<7
formula=Path('research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve();data=formula.read_bytes();assert sha(data)==plan['original_sha256']
roster=(hitting/'regional-first-four/canonical-roster.json').read_bytes();assert sha(roster)==plan['roster_sha256'];leaves=json.loads(roster)
assert plan['case1215']==leaves[1215] and plan['case1217']==leaves[1217]
prev=json.loads((here/plan['extra_blue241_justification']['source_cover']).read_bytes())
assert prev['parent_guard']==plan['extra_blue241_justification']['forbidden_if_red'] and set(prev['parent_guard'])<=set(leaves[1215]+[241])
rows=[list(map(int,l.split()[:-1]))for l in data.decode().splitlines()[1:]]
for g in plan['groups']:
    a=set(g['guard']+[-x for x in g['choices']]);hs=g['original_hints'];assert hs
    for k,h in enumerate(hs):
        c=rows[h-1];assert not any(x in a for x in c);left=[x for x in c if -x not in a]
        if k==len(hs)-1:assert not left
        else:assert len(left)==1;a.add(left[0])
replay=verifier(data);out=Path('receipts').resolve();out.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory()as td:
    work=Path(td);src=(hitting/'hitting.cpp').read_bytes();maker=hitting/'make_tree.py'
    assert git(src)=='a18ccffcfde901f82e1cb84aeba3ce9dbfadaf74' and git(maker.read_bytes())=='33e64fc74542c097728ce23fc26ada4007bee613'
    (work/'hitting.cpp').write_bytes(src);subprocess.run([sys.executable,str(maker)],cwd=work,check=True)
    cpp=work/'hitting_tree.cpp';code=cpp.read_text();m='if(edge<0)throw std::logic_error("satisfying branch cannot yield refutation");'
    assert code.count(m)==1 and code.count('proof_words>250000')==1;cpp.write_text(code.replace(m,'if(edge<0)return;').replace('proof_words>250000','proof_words>16000000'))
    subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',str(cpp),'-o',str(work/'hit')],check=True)
    js=hitting/'native-adaptive/near-1211/source-search.cjs';assert git(js.read_bytes())=='fa803b8ad86784903f37ee443abe463ae502eb76'
    for index in range(part,len(plan['tasks']),7):
        t=plan['tasks'][index];name=t['group']+'-red'+str(t['choice']);g=t['guard'];definition=next(q for q in plan['groups']if q['name']==t['group']);j=definition['choices'].index(t['choice']);assert g==definition['guard']+[-x for x in definition['choices'][:j]]+[t['choice']]
        (work/'guard').write_text(' '.join(map(str,g))+'\n');(work/'guard.json').write_text(json.dumps({'guard':g}));binary=work/'hitting-certificate.bin';binary.unlink(missing_ok=True)
        observed=t['previously_observed_adaptive_words'];record=dict(head=os.environ['GITHUB_SHA'],index=index,scope=t,original_sha256=sha(data),source_checked=False)
        if observed:
            p=subprocess.run(['node',str(js),str(work/'guard.json'),str(observed+10),str(binary)],cwd=work,capture_output=True,text=True);assert p.returncode==0,(p.stdout,p.stderr)
            record['method']='pinned-adaptive-reconstruction';assert len(binary.read_bytes())==2*observed
        else:
            def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
            p=subprocess.run([str(work/'hit'),str(formula),'390','cube','guard'],cwd=work,capture_output=True,text=True,preexec_fn=no_core);record.update(native_exit=p.returncode,native_stderr=p.stderr[-900:],method='natural-original')
            if p.returncode!=20:
                if p.returncode==10:raise RuntimeError('candidate model, investigate exact original row semantics: '+p.stdout[-1200:])
                assert (p.returncode==0 and 'UNKNOWN' in p.stdout) or 'bounded proof output exceeded' in p.stderr
                binary.unlink(missing_ok=True);p=subprocess.run(['node',str(js),str(work/'guard.json'),'3200000',str(binary)],cwd=work,capture_output=True,text=True)
                record.update(method='natural-then-pinned-adaptive',adaptive_exit=p.returncode)
                if p.returncode:assert p.returncode==1 and not binary.exists() and json.loads(p.stdout)['capped']
        if binary.exists():
            b=binary.read_bytes();stats=replay(b,g);packed=gzip.compress(b,6,mtime=0);(out/(name+'.u16.gz')).write_bytes(packed);record.update(source_checked=True,original_replay=stats,raw_sha256=sha(b),gzip_sha256=sha(packed))
        (out/(name+'.json')).write_text(json.dumps(record,indent=2)+'\n');print('SIGNED SOURCE',name,record['source_checked'],record.get('raw_sha256'),record.get('original_replay'),flush=True)
