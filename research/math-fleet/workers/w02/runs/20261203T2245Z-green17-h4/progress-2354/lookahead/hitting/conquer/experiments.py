from pathlib import Path
import os,subprocess,json,re
p=Path(__file__).resolve().parent
cad='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
base=p.parent.parent.parent/'certificate/h4.cnf';rows=base.read_text().splitlines()[1:]
for label,cf in [('mixed',p.parent/'probing/medium-assumptions.txt'),('heldout',p.parent/'learned/held-out.txt')]:
 for depth in (0,1,2,3,4):
  out=p/f'{label}-{depth}';out.mkdir(exist_ok=True)
  if depth:
   r=subprocess.run([str(p/'cuber'),str(base),'15','cube',str(cf)],env={**os.environ,'H4_CUT_DEPTH':str(depth)},cwd=out,capture_output=True,text=True)
   assert 'COVER_EXPORTED' in r.stdout,r.stdout
   cubes=(out/'cubes.txt').read_text().splitlines()
  else:cubes=[cf.read_text().strip()+' 0']
  inst=out/'cover.icnf';inst.write_text('p inccnf\n'+'\n'.join(rows)+'\n'+''.join('a '+c+'\n' for c in cubes))
  r=subprocess.run([cad,'-t','7',str(inst)],cwd=out,capture_output=True,text=True)
  (out/'solver.log').write_text(r.stdout+r.stderr)
  (out/'status.json').write_text(json.dumps({'cubes':len(cubes),'result':r.returncode,'seconds':re.findall(r'total real time since initialization:\s+([\d.]+)',r.stdout)[-1:]})+'\n')
  assert r.returncode in (0,20), (r.returncode,r.stderr)
