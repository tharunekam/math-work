"""Build the original weak-test theory and the exact strict binary and ternary criteria."""
from pathlib import Path
import os,subprocess,sys,tempfile
d=Path(__file__).resolve().parent
names=['CapacityQuadratics','StrictCapacityInterior','PositiveKernelCriterion']
expected={'StrictCapacityInterior':['interior_test_iff','strict_schur_interior'],'PositiveKernelCriterion':['positive_kernel_criterion']}
with tempfile.TemporaryDirectory()as tmp:
 for name in names:
  folder=d.parent.parent/'few-capacity-values' if name=='CapacityQuadratics' else d
  r=subprocess.run([sys.argv[1]if len(sys.argv)>1 else 'lean','-j1','-M800','-o',str(Path(tmp)/(name+'.olean')),name+'.lean'],env={**os.environ,'LEAN_PATH':tmp},cwd=folder,check=True,capture_output=True,text=True)
  log=r.stdout+r.stderr
  assert 'sorryAx'not in log and 'error:'not in log
  for thm in expected.get(name,[]):
   assert f"'W113.CapacityQuadratics.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log.splitlines()
  print(name,flush=True)
