import pathlib,json,tempfile,subprocess,time
p=pathlib.Path(__file__).resolve().parent;s=(p/'resolve-evidence.py').read_text().split('# Inspect the proof-tree')[0]
s=s.replace("repo=Path((p/'temporary-bare-path.txt').read_text().strip())","repo=Path(tempfile.mkdtemp(prefix='w04-prepub-final-main-'));subprocess.run(['git','-C',str(repo),'init','--bare','--quiet'],check=True)")
s=s.replace("fetch([ad['canonical']],True,'blob:none');head=ad['canonical'];","git('fetch','--no-tags','--depth=1','--filter=blob:none',remote,'a36a3a5d54ba48479e176bf4c03ebdc322f96e70');head=git('rev-parse','FETCH_HEAD').stdout.strip();(repo/'objects/info/alternates').write_text(str((p.parent/'checkout/.git/objects').resolve())+chr(10));")
s=s.replace("(p/'canonical-inspection.json')","(p/'canonical-final.json')")
exec(s)
chain=[head]
for _ in range(16):
 if chain[-1] in (ad['canonical'],c['parent']):break
 res=git('cat-file','commit',chain[-1],check=False)
 if res.returncode:break
 pars=[ln.split()[1] for ln in res.stdout.split('\n\n')[0].splitlines() if ln.startswith('parent ')]
 if not pars:break
 chain.append(pars[0])
out['observed_first_parent_chain_to_earlier_snapshot']=chain
(p/'canonical-final.json').write_text(json.dumps(out,indent=2)+'\n')
print(head,chain,flush=True)
