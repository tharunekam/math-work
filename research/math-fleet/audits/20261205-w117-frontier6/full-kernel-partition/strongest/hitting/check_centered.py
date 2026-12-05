"""Verify the exact centered 10,165-word tree with the pinned W117 ordinary Lean AP kernel."""
from pathlib import Path
import hashlib,json,subprocess,tempfile,time,os,zipfile,re
D=Path(__file__).resolve().parent;T=D/'template256';S=T/'staged';log=T/'ordinary-kernel';log.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
verified=json.loads((T/'staged-manifest.json').read_bytes());assert verified['checked_preorder_nodes']==10165 and verified['generated_cut_count']==77
branch=Path('/workspace/scratch/3a5d334baf73/green17-chunks/ap-only/checked-window-46.zip');assert sha(branch.read_bytes())=='0039168c102294622a13f999993989e296cc42fee476ad8c4058f6da7ac04baf'
with zipfile.ZipFile(branch) as z:
 for n,h in [('APCore','9d56740457506b1a42aa5abce8ca75fe28dedcddecf35bb5741cb6e6154414c7'),('APWindow','6da1d454776df7600bd185a85a65f74a96f37a4a15d7cff8291f9b786555b45d')]:
  b=z.read(n+'.olean');assert sha(b)==h;(S/(n+'.olean')).write_bytes(b)
  if n=='APCore':assert z.read(n+'.lean')==(S/'APCore.lean').read_bytes()
  else:(S/(n+'.lean')).write_bytes(z.read(n+'.lean'))
lean=Path('/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean')
v=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in v
(S/'CenterTransfers.lean').write_text('''import APJoined
import APAnyPattern
namespace Green17Centered
open GreenAPWindow
theorem inside : ∀ x ∈ GreenAP256.seed, x < 256 := by
  intro x h
  simp [GreenAP256.seed] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst x <;> decide
theorem forbidden : PatternExcluded GreenAP256.seed := by
  intro f hr hp
  exact GreenAP256.templateEight hr hp
theorem allForward {f : Nat → Bool} {b : Nat} (hb : b ≤ 22)
    (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ GreenAP256.seed.map (fun x => b+x), f y = true :=
  forward_pattern inside forbidden hb hr hp
theorem allBackward {f : Nat → Bool} {b : Nat} (hb : b ≤ 22)
    (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ GreenAP256.seed.map (fun x => b+(255-x)), f y = true :=
  backward_pattern inside forbidden hb hr hp
end Green17Centered
#print axioms Green17Centered.allForward
#print axioms Green17Centered.allBackward
''')
mods=['APAnyPattern','APStates',*[m for m in verified['modules'] if m not in {'APCore','APStates','APJoined'}],'APJoined','CenterTransfers']
env=dict(os.environ,LEAN_PATH=str(S));results=[]
for m in mods:
 p=S/(m+'.lean');ob=S/(m+'.olean');receipt=log/(m+'.json');digest=sha(p.read_bytes())
 if m in verified['source_sha256']:assert digest==verified['source_sha256'][m]
 if receipt.is_file() and ob.is_file():
  r=json.loads(receipt.read_bytes())
  if r['exit']==0 and r['source_sha256']==digest and r['object_sha256']==sha(ob.read_bytes()):results.append(r);continue
 command=[str(lean),'-j1','-o',ob.name,p.name];start=time.monotonic()
 with tempfile.TemporaryFile(mode='w+') as out:
  job=subprocess.Popen(command,cwd=S,env=env,stdout=out,stderr=subprocess.STDOUT)
  _,status,usage=os.wait4(job.pid,0);job.returncode=os.waitstatus_to_exitcode(status);out.seek(0);stdout=out.read()
 r=dict(source=m,source_sha256=digest,lean=v,command=command,seconds=round(time.monotonic()-start,3),max_rss_kib=usage.ru_maxrss,exit=job.returncode,stdout=stdout)
 if job.returncode==0:r['object_sha256']=sha(ob.read_bytes())
 receipt.write_text(json.dumps(r,indent=2)+'\n')
 if job.returncode!=0 or re.search('error:|warning:|sorryAx',stdout):raise RuntimeError(r)
 results.append(r);print(m,r['seconds'],r['max_rss_kib'],flush=True)
report=dict(verified=True,template=verified,core_sha256=sha((S/'APCore.olean').read_bytes()),window_sha256=sha((S/'APWindow.olean').read_bytes()),ordinary_lean_objects=len(results),checked=results)
(log/'complete.json').write_text(json.dumps(report,indent=2)+'\n')
