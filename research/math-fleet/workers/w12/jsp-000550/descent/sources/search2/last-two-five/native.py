"""Recompute the exact arithmetic inputs with the previously certified Mumford formulas."""
from pathlib import Path
import argparse, subprocess, tempfile, shutil, os, sys
p=argparse.ArgumentParser()
p.add_argument('--case',choices=('3','43'),required=True)
p.add_argument('--gp',required=True)
p.add_argument('--produce',action='store_true')
args=p.parse_args()
here=Path(__file__).resolve().parent
gen=here.parents[1]/'general'
case=here/f'r{args.case}'
gp=Path(args.gp).resolve()
env=dict(os.environ)
env['LD_LIBRARY_PATH']=str(gp.parent.parent/'lib/x86_64-linux-gnu')
def run(cmd,dest):
    res=subprocess.run(list(map(str,cmd)),capture_output=True,env=env,check=True)
    if res.stderr:raise Exception(res.stderr.decode())
    if args.produce:(case/dest).write_bytes(res.stdout)
    else:assert res.stdout==(case/dest).read_bytes()
    print('verified',dest,flush=True)
base=[gp,'-fq','-s','220M',case/'parameters.gp',gen/'ratio2/twist4-certificate/even.gp',here/'kummer.gp']
for script,dest in [(gen/'ratio6_12-arch-shared/samples.gp','dup_samples.txt'),(here/'pole.gp','pole.txt'),
                    (gen/'ratio6_12-arch-shared/controls.gp','height_bits.txt')]:
    run(base+[script],dest)
with tempfile.TemporaryDirectory() as td:
    t=Path(td)
    shutil.copyfile(gen/'ratio32-arch/duplication.py',t/'duplication.py')
    shutil.copyfile(case/'dup_samples.txt',t/'dup_samples.txt')
    run([sys.executable,t/'duplication.py'],'duplication.json')
