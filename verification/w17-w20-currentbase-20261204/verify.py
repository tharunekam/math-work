import json,subprocess,sys
from pathlib import Path
manifest=json.loads(Path(sys.argv[1]).read_text())
repo=Path(sys.argv[2]).resolve()
def git(*args):
 return subprocess.check_output(["git","-C",str(repo),*args],text=True).strip()
def entry(path):
 raw=git("ls-tree","HEAD","--",path)
 if not raw:return None
 left,name=raw.split("\t",1)
 mode,kind,oid=left.split()
 if name!=path or kind!="blob" or mode not in ("100644","100755"):raise ValueError("nonregular input "+path)
 return oid
out={"equivalent":False,"base":manifest["base"],"baseline":manifest["baseline"],"present":[],"absent":[]}
try:
 out["actual_head"]=git("rev-parse","HEAD")
 if out["actual_head"]!=manifest["base"]:raise ValueError("wrong immutable checkout")
 for item in manifest["present"]:
  actual=entry(item["path"])
  out["present"].append({"path":item["path"],"expected":item["git_blob"],"actual":actual})
  if actual!=item["git_blob"]:raise ValueError("changed canonical input "+item["path"])
 for path in manifest["absent"]:
  actual=entry(path)
  out["absent"].append({"path":path,"actual":actual})
  if actual is not None:raise ValueError("previously absent path now exists "+path)
 out["equivalent"]=True
except Exception as e:
 out["error"]=str(e)
Path("receipt.json").write_text(json.dumps(out,indent=2)+"\n")
print("W17_CURRENT_BASE_IDENTITY "+json.dumps(out,sort_keys=True),flush=True)
sys.exit(0 if out["equivalent"] else 1)
