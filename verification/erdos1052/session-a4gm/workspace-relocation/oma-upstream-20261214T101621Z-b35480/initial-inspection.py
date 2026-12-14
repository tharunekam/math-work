from pathlib import Path
import datetime,json,os,stat,subprocess
src=Path("/workspace/scratch/423311be99f4/oma-upstream")
base=Path("/home/agent/.codex/skills/remote-skills/.math-runtime-sess-20261214-0603-a4gm")
def usage(p):
 s=os.statvfs(p);return {"path":str(p),"free_bytes":s.f_bavail*s.f_frsize,"free_inodes":s.f_favail,"device":os.stat(p).st_dev}
anc=set();pid=os.getpid()
while pid>0 and pid not in anc:
 anc.add(pid)
 try:pid=int(Path("/proc",str(pid),"stat").read_text().split(") ",1)[1].split()[1])
 except (FileNotFoundError,ValueError,IndexError):break
users=[]
def within(value):return value==str(src) or value.startswith(str(src)+"/")
for proc in Path("/proc").iterdir():
 if not proc.name.isdigit() or int(proc.name) in anc:continue
 hits=[]
 for kind in ("cwd","exe"):
  try:
   value=os.readlink(proc/kind)
   if within(value):hits.append({"kind":kind,"target":value})
  except (PermissionError,FileNotFoundError,ProcessLookupError):pass
 try:
  for fd in (proc/"fd").iterdir():
   try:
    value=os.readlink(fd)
    if within(value):hits.append({"kind":"fd","target":value})
   except (PermissionError,FileNotFoundError,ProcessLookupError):pass
 except (PermissionError,FileNotFoundError,ProcessLookupError):pass
 try:
  if str(src).encode() in (proc/"cmdline").read_bytes():hits.append({"kind":"command_line_path_reference"})
 except (PermissionError,FileNotFoundError,ProcessLookupError):pass
 if hits:
  try:name=(proc/"comm").read_text().strip()
  except OSError:name="unknown"
  users.append({"pid":int(proc.name),"name":name,"references":hits})
result={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"source_exists":src.exists(),"source_is_symlink":src.is_symlink(),"source_link":os.readlink(src) if src.is_symlink() else None,"space":[usage(src.parent),usage(base)],"active_users":users,"git":[],"symlinks":[],"specials":[],"regular_files":0,"bytes":0,"hardlinked_files":[]}
if src.is_dir() and not src.is_symlink():
 for current,dirs,files in os.walk(src,followlinks=False):
  for name in dirs+files:
   p=Path(current)/name;s=p.lstat();rel=str(p.relative_to(src))
   if stat.S_ISLNK(s.st_mode):result["symlinks"].append({"path":rel,"target":os.readlink(p)})
   elif stat.S_ISREG(s.st_mode):
    result["regular_files"]+=1;result["bytes"]+=s.st_size
    if s.st_nlink>1:result["hardlinked_files"].append({"path":rel,"links":s.st_nlink})
   elif not stat.S_ISDIR(s.st_mode):result["specials"].append({"path":rel,"mode":s.st_mode})
 for args in (["rev-parse","HEAD"],["rev-parse","--show-toplevel"],["rev-parse","--git-common-dir"],["status","--porcelain=v1","--untracked-files=all"]):
  command=["git","--no-optional-locks","-C",str(src),*args]
  r=subprocess.run(command,capture_output=True,timeout=30)
  result["git"].append({"command":command,"exit_code":r.returncode,"stdout":r.stdout.decode(),"stderr":r.stderr.decode()})
print(json.dumps(result,indent=2))
