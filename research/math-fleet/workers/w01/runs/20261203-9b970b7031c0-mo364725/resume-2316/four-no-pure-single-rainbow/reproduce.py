from pathlib import Path
import hashlib,json,subprocess,sys
root=Path(__file__).resolve().parent
scripts=['rebuild_catalog.py','single_triple.py','lift_search.py','orbit_scout.py','geometric_sieve.py']
for script in scripts:subprocess.run([sys.executable,'-B',str(root/script)],cwd=root,check=True)
data=json.loads((root/'stage4.json').read_text());assert data['eliminated']==358 and not data['unresolved']
receipt={'scripts':{s:hashlib.sha256((root/s).read_bytes()).hexdigest()for s in scripts},'cpp':{s:hashlib.sha256((root/s).read_bytes()).hexdigest()for s in ['projected.cpp','incremental_search.cpp']},'outputs':{s:hashlib.sha256((root/s).read_bytes()).hexdigest()for s in ['catalog-receipt.json','stage1.json','stage2.json','stage3.json','stage4.json']},'all_processes_exit_zero':True,'remaining_supports':0,'full_lean_formalization':False,'independent_complete_audit':'pending'}
(root/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
names=[p.name for p in root.iterdir()if p.is_file()and p.suffix in{'.py','.cpp','.json','.md','.log','.txt'}and p.name!='SHA256SUMS']
(root/'SHA256SUMS').write_text(''.join(hashlib.sha256((root/n).read_bytes()).hexdigest()+'  '+n+'\n'for n in sorted(names)))
print(json.dumps(receipt))
