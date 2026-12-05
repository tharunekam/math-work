from pathlib import Path
import gzip,hashlib,json,subprocess,tempfile
D=Path(__file__).resolve().parent;R=D.parents[1]
sha=lambda b:hashlib.sha256(b).hexdigest()
source=R/'whole-verified/frontier6.ptree.gz';assert sha(source.read_bytes())=='5c4aba51c691a39350de2dd7054ee2f69e61af424aebbfd92caf8ae70cc0c344'
with tempfile.TemporaryDirectory() as td:
 t=Path(td);raw=gzip.decompress(source.read_bytes());assert sha(raw)=='90638bc0fbf45311821926d3380cbcb5050a7cfa8780323ab4fbc5da3cf12515';(t/'orig').write_bytes(raw);exe=t/'project'
 subprocess.run(['g++','-O2','-std=c++20',str(D/'project.cpp'),'-o',str(exe)],check=True)
 out=[]
 for k in (1,2,3):
  result=subprocess.run([str(exe),str(t/'orig'),str(t/'pruned'),str(k)],capture_output=True,text=True,check=True)
  d=json.loads(result.stdout);pr=(t/'pruned').read_bytes();d.update(enabled=k,tagged_postfix_sha256=sha(pr),source_postfix_sha256=sha(raw));out.append(d)
  assert d['new_leaves']==d['original_terminals']-sum(d[v] for v in ['four_red_original_terminals_replaced','five_red_original_terminals_replaced'])+sum(d[v] for v in ['four_red_lemma_uses','five_red_lemma_uses'])
  print(k,d,flush=True)
 (D/'conditional-estimates.json').write_text(json.dumps(out,indent=2)+'\n')
