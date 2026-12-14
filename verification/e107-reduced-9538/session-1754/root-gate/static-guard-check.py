from pathlib import Path
import hashlib,importlib.util,json,py_compile,subprocess,sys,tempfile
d=Path("/workspace/scratch/dd8908015711/session1754")
script=d/"root-reuse-check.py"
py_compile.compile(str(script),doraise=True)
spec=importlib.util.spec_from_file_location("rootreuse",script)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
for path in ("../escape","/absolute","x/../../escape","bad\0path",""):
 try:m.relative(path)
 except ValueError:pass
 else:raise AssertionError("unsafe path accepted")
with tempfile.TemporaryDirectory(dir=d) as td:
 t=Path(td)
 for label,request,rc,status in [
  ("disabled",json.loads((d/"request.json").read_text()),2,"DISABLED_UNBOUND"),
  ("schema",{"schema":"forged","enabled":True},1,"REJECTED_OR_INCOMPLETE")]:
  p=t/(label+".json");p.write_text(json.dumps(request))
  out=t/label
  argv=[sys.executable,str(script),"--request",str(p),"--evidence",str(t),"--artifacts",str(t),"--formal",str(t),"--lean-bin",str(t),"--output",str(out)]
  run=subprocess.run(argv,capture_output=True,text=True)
  assert run.returncode==rc,(run.returncode,run.stdout,run.stderr)
  r=json.loads((out/"result.json").read_text())
  assert r["status"]==status and not r["complete"] and not r["commands"]
for name in ["root-reuse-check.py","request.json","README.md","static-guard-check.py"]:
 b=(d/name).read_bytes()
 print(json.dumps({"name":name,"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}))
print("Python syntax, disabled request, wrong schema and unsafe relative-path guards passed; no Lean invocation.")
