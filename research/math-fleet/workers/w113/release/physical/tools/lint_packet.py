from pathlib import Path
import os, subprocess, sys, json, hashlib
here=Path(__file__).resolve().parent
ws=here.parents[1];name=sys.argv[1];here=Path(sys.argv[2]).absolute() if len(sys.argv)>2 else here;p=here/(name+'-physical-files.json')
report=json.loads(p.read_bytes());dirty=False
for a in report:
 f=here/a['file']
 assert f.stat().st_size==a['source_bytes'] and hashlib.sha256(f.read_bytes()).hexdigest()==a['sha256']
 if a.get('lint_ok'):continue
 cmd=[sys.executable,'-I',str(ws/'verifier/upstream/tools/lint.py'),a['file'],str(ws/'verifier/upstream/data/catalog.json')]
 if os.environ.get('OMA_LINT_ID_CACHE'):
  cmd.extend(['--id-cache',os.environ['OMA_LINT_ID_CACHE']])
 proc=subprocess.run(cmd,cwd=here,capture_output=True)
 if not proc.stdout:
  print('Linter process terminated',proc.returncode,proc.stderr.decode()[:1200],flush=True);sys.exit(1)
 d=json.loads(proc.stdout);a.update(lint_ok=d['ok'],errors=d['errors']);q=p.with_suffix('.pending');q.write_text(json.dumps(report,indent=2)+'\n');os.replace(q,p)
 print(a['node'],a['source_bytes'],a['lint_ok'],a['errors'],flush=True)
 assert d['ok']
