"""Seal only final proof sources, their generated-data inputs, and verification material."""
from pathlib import Path
import datetime, gzip, hashlib, io, json, re, tarfile
root=Path(__file__).parent.resolve()
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def put(name,obj):(root/name).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
mods=(root/'modules.txt').read_text().splitlines()
axioms={'propext','Classical.choice','Quot.sound'}
checks=[]
logs=[]
for m in mods:
    src=root/(m+'.lean');log=root/(m+'.log')
    assert (root/(m+'.olean')).is_file() and (root/(m+'.exit')).read_text().strip()=='0',m
    raw=log.read_text()
    assert not re.search(r'error|sorryAx|native_decide|warning',raw,re.I),m
    for match in re.findall(r'depends on axioms: \[([^\]]*)\]',raw):
        assert set(match.split(', '))<=axioms,(m, match)
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',src.read_text()),m
    checks.append({'module':m,'exit':0,'command':f'bash run-lean.sh -o {m}.olean {m}.lean','source_sha256':digest(src),'stdout_stderr_sha256':digest(log)})
    logs.append(f'$ bash run-lean.sh -o {m}.olean {m}.lean\n'+raw+'[exit 0]\n')
assert len((root/'Axioms.log').read_text().splitlines())==309
assert '25 generated Lean modules match' in (root/'generation.log').read_text()
(root/'kernel.log').write_text(''.join(logs))
put('checks.json', checks)
extras=['README.md','modules.txt','build.sh','run-lean.sh','replay.sh','generate.py','advance.py','covergen.py','survivor_gen.py','auditgen.py','check-generation.py','seal.py','generation.log','toolchain.log','checks.json','kernel.log']
payload=sorted([m+e for m in mods for e in ['.lean','.log']]+extras)
payloadsha=hashlib.sha256(''.join(digest(root/n)+'  '+n+'\n' for n in payload).encode()).hexdigest()
receipt={'status':'kernel_checked_research_lemma','as_of_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'worker':'w01','original':'mo-364725','original_status':'open','official_catalog_checker_run':False,'namespace':'W01MO364725.TwoComponent','final_theorem':'finite_classification','final_source':'Main.lean','final_source_sha256':digest(root/'Main.lean'),'lean_version':(root/'toolchain.log').read_text().strip(),'mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474','formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','modules_checked':len(mods),'public_theorems_axiom_audited':309,'private_helpers_axiom_audited':3,'axiom_union':sorted(axioms),'proof_of_finite_assertions':'ordinary decide/kernel reduction, case splitting and mathematical proofs','masks':4096,'edge_assignments':15625,'four_face_table_size':257,'candidate_count':333,'excluded':332,'survivor':1930,'survivor_relations_up_to_sign':4,'physical_support':'all four face occurrences checked before coefficient cancellation','check_records_sha256':digest(root/'checks.json'),'axioms_log_sha256':digest(root/'Axioms.log'),'combined_log_sha256':digest(root/'kernel.log'),'payload_sha256':payloadsha,'source_note_sha256':'ddd1c99016cb98d721a89afad4c46e7299f0c5b19596de7f88640c87b50b691b','independent_python_sha256':'10c61cd52a474a71fc75b268513ae89ca307ac0a46f8e95f6e8ac7af9d9bb76b','independent_result_sha256':'30c1a276e1180e56078c06d2ada6887606cbce475a43fb79e55976db1c97ee18'}
put('receipt.json',receipt)
files=sorted(payload+['receipt.json'])
(root/'SHA256SUMS').write_text(''.join(digest(root/n)+'  '+n+'\n' for n in files))
with (root/'two-component-lean.tar.gz').open('wb') as target:
    with gzip.GzipFile(fileobj=target,mode='wb',mtime=0,filename='') as gz, tarfile.open(fileobj=gz,mode='w') as tar:
        for n in sorted(files+['SHA256SUMS']):
            data=(root/n).read_bytes();ent=tarfile.TarInfo('two-component-lean/'+n)
            ent.size=len(data);ent.mode=0o755 if n.endswith('.sh') else 0o644
            tar.addfile(ent,io.BytesIO(data))
(root/'archive.sha256').write_text(digest(root/'two-component-lean.tar.gz')+'  two-component-lean.tar.gz\n')
print('archive',digest(root/'two-component-lean.tar.gz'),'receipt',digest(root/'receipt.json'),'manifest',digest(root/'SHA256SUMS'))
