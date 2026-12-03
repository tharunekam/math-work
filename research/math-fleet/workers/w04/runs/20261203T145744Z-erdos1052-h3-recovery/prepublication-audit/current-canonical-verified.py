from pathlib import Path
import urllib.request,json,subprocess,tempfile,datetime,hashlib,time
p=Path(__file__).resolve().parent;staging='a36a3a5d54ba48479e176bf4c03ebdc322f96e70';g=p.parent/'fork-candidate'
u='https://api.github.com/repos/lefttosolve2/open-math-agents/git/ref/heads/main'
try:
 with urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':'math-fleet-read-only'}),timeout=12) as r: head=json.load(r)['object']['sha'];dt=r.headers.get('Date')
except Exception:
 head='ac076b127c02829afe6a2a68c83e51a0d71b34bf';dt='2026-12-03T15:31:00Z (earlier advertised main fallback)'
z=Path(tempfile.mkdtemp(prefix='w04-readonly-current-canonical-'));subprocess.run(['git','-C',z,'init','--bare','--quiet'],check=True)
s=(g/'fetch_known_objects.py').read_text();s=s.replace('out=Path(__file__).resolve().parent','out=Path('+repr(str(z))+')').replace('repo,sha=sys.argv[1:]','repo,sha="lefttosolve2/open-math-agents",'+repr(head)).replace("str(out/'basis.git')","str(out)")
exec(s,{'__file__':str(p/'current-canonical-verified.py')})
alts=[g/'basis.git/objects',Path((p/'temporary-bare-path.txt').read_text().strip())/'objects',p.parent/'checkout/.git/objects'];(z/'objects/info/alternates').write_text(''.join(str(q)+'\n' for q in alts))
s=(p/'resolve-evidence.py').read_text().split('# Inspect the proof-tree')[0]
s=s.replace("repo=Path((p/'temporary-bare-path.txt').read_text().strip())","repo=Path("+repr(str(z))+")").replace("fetch([ad['canonical']],True,'blob:none');head=ad['canonical'];","head="+repr(head)+";").replace("(p/'canonical-inspection.json')","(p/'canonical-present-tip.json')")
ctx={'__file__':str(p/'resolve-evidence.py')};exec(s,ctx);a=ctx['out'];chain=[head]
for _ in range(20):
 r=subprocess.run(['git','-c','protocol.allow=never','-C',z,'cat-file','-p',chain[-1]],capture_output=True,text=True)
 if r.returncode:break
 roots=[x[7:] for x in r.stdout.split('\n\n')[0].splitlines() if x.startswith('parent ')]
 if not roots:break
 chain.append(roots[0])
 if chain[-1]==ctx['c']['parent']:break
a['observed_first_parent_chain_to_earlier_snapshot']=chain;a['ref_read_utc']=dt;a['proof_artifact_basis']=staging;(p/'canonical-present-tip.json').write_text(json.dumps(a,indent=2)+'\n');print(head,dt,chain,flush=True)
