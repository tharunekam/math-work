from pathlib import Path
import json,hashlib,subprocess,sys,time
root=Path(__file__).resolve().parent;pop=root.parent/'original-src/census/population21'
manifest=json.loads((pop/'manifest.json').read_bytes()); binary=root/'enumerate'
cmd=['c++','-std=c++20','-O3','-Wall','-Wextra','-Werror',str(root/'enumerate.cpp'),'-o',str(binary)]
subprocess.run(cmd,check=True)
run=[str(binary)]
for c in manifest['chunks']:
 p=pop/c['name'];assert hashlib.sha256(p.read_bytes()).hexdigest()==c['sha256']
 run.extend([str(p),str(c['prior'])])
lo,hi=map(int,sys.argv[1:]);run.extend([str(lo),str(hi)]);t=time.monotonic()
p=subprocess.run(run,check=True,text=True,capture_output=True);assert not p.stderr
fields=['first','end','fronts_passing_first_test','fronts_with_words','suffix_nodes','physical_words','words_passing_separate_reverse_test','forward_pairs','pair_upper_after_separate_tests','word_sum_mod_2pow64']
vals=list(map(int,p.stdout.split()));assert len(vals)==len(fields) and vals[:2]==[lo,hi]
data=dict(compile=cmd,command=run,input_sha256=manifest['unpacked_uint64_le_sha256'],source_sha256=hashlib.sha256((root/'enumerate.cpp').read_bytes()).hexdigest(),values=dict(zip(fields,vals)),stdout=p.stdout,exit_status=0,seconds=time.monotonic()-t)
(root/f'fronts-{lo}-{hi}.json').write_text(json.dumps(data,indent=2)+'\n');print(p.stdout,flush=True)
