"""Generate and check small exact interval sums for A093811's two sharp prefix bounds."""
import argparse
import hashlib
import json
from math import prod
import os
from pathlib import Path
import shutil
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default="lean")
parser.add_argument("--output", required=True, type=Path)
args = parser.parse_args()
out = args.output.resolve()
out.mkdir(exist_ok=True, parents=True)
shutil.copyfile(Path(__file__).with_name("HeadCore.lean"), out / "HeadCore.lean")
p = [1] + [prod(map(int, str(i))) for i in range(1, 1000)]
def intervals(a,b,qend,lim):
 vals=[max(p[a//q:b//q+1]) for q in range(1,qend+1)]
 if sum(vals)<=lim:return [(a,b,vals)]
 m=(a+b)//2
 return intervals(a,m,qend,lim)+intervals(m+1,b,qend,lim)
mods=[]
for qend,lim in [(99,2076),(999,4007)]:
 for a,b,vals in intervals(0,999,qend,lim)+[(999,999,[p[999//q] for q in range(1,qend+1)])]:
  witness=a==b==999;n=f'B{qend}x{a}';mods.append(n)
  t='prelude\nimport HeadCore\nnamespace A093811.ThreeDigitEnvelope\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\n'
  expr=f'sumAt 999' if witness else f'intervalSum {a} {b}'
  rule='extend_sum 999' if witness else f'extend_interval {a} {b}'
  f='(fun q => digitP 3 (999/q))' if witness else f'(fun q => localCap ({a}/q) ({b}/q-{a}/q))'
  t+=f'private theorem step0 : {expr} 0 = 0 := rfl\n'
  for s in range(0,qend,10):
   k=min(10,qend-s);start=sum(vals[:s]);batch=sum(vals[s:s+k])
   t+=f'private theorem part{s} : chunk {f} {s} {k} = {batch} := rfl\n'
   t+=f'private theorem step{s+k} : {expr} {s+k} = {start+batch} := by\n  calc\n    _ = _ := {rule} {s} {k}\n    _ = _ := by rw [step{s},part{s}]\n'
  t+=f'theorem verified{n} : {expr} {qend} = {sum(vals)} := step{qend}\nend A093811.ThreeDigitEnvelope\n'
  (out/(n+'.lean')).write_text(t)
assembly='prelude\n'+'\n'.join('import '+n for n in mods)+'\nnamespace A093811.ThreeDigitEnvelope\n'
for qend,lim in [(99,2076),(999,4007)]:
 assembly+=f'theorem bound{qend} {{y : Nat}} (hy : y<1000) : sumAt y {qend} ≤ {lim} := by\n'
 rows=intervals(0,999,qend,lim)
 for idx,(a,b,vals) in enumerate(rows):
  if idx<len(rows)-1:assembly+=f'  by_cases case{a} : y≤{b}\n';pre='  · '
  else:pre='  '
  assembly+=f'{pre}have h := intervalSum_sound (lo:={a}) (hi:={b}) (y:=y) (by omega) (by omega) {qend}\n'
  indent='    ' if idx<len(rows)-1 else '  '
  assembly+=f'{indent}rw [verifiedB{qend}x{a}] at h\n{indent}omega\n'
assembly+='theorem sharp_maxima : (∀ y, y<1000 → sumAt y 99≤2076 ∧ sumAt y 999≤4007) ∧ sumAt 999 99=2076 ∧ sumAt 999 999=4007 :=\n  ⟨fun _ h => ⟨bound99 h,bound999 h⟩,verifiedB99x999,verifiedB999x999⟩\n#print axioms sharp_maxima\nend A093811.ThreeDigitEnvelope\n'
(out/'BProof.lean').write_text(assembly)

env = dict(os.environ)
env["LEAN_PATH"] = str(out) + (":" + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
report = {}
for name in ["HeadCore", *mods, "BProof"]:
    source = out / (name + ".lean")
    command = [args.lean, "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    started = time.monotonic()
    result = subprocess.run(command, cwd=out, env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    report[name] = {
        "exit": result.returncode,
        "seconds": round(time.monotonic()-started, 2),
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "diagnostics": log,
    }
    (out / "kernel-receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(name, result.returncode, log, flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
assert "sorryAx" not in report["BProof"]["diagnostics"]
assert "sharp_maxima" in report["BProof"]["diagnostics"]
