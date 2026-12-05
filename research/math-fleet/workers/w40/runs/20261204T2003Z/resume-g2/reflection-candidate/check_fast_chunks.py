"""Kernel-check each of the fifteen outer matrix chunks and link the exact one-premise root."""
from pathlib import Path
import argparse,json,subprocess,sys
from assemble import balance
from fast_root import fast_checks
p=argparse.ArgumentParser();p.add_argument('lean',type=Path);p.add_argument('work',type=Path);p.add_argument('standalone',type=Path);a=p.parse_args()
here=Path(__file__).resolve().parent;wd=a.work.resolve();out=here/'outer-objects';out.mkdir(exist_ok=True)
def check(name,src,scope):
    dest=wd/(name+'.lean');receipt=out/(name+'.json');dest.write_text(src)
    if (wd/(name+'.olean')).exists() and receipt.exists() and json.loads(receipt.read_text()).get('exit')==0:return
    subprocess.run([sys.executable,str(here/'check.py'),str(a.lean),str(dest),str(wd),str(receipt),'--scope',scope],check=True)
ns='namespace W40FullCover\nopen W40Reflection W40Coloring W40PairData W40FullPairs\n'
defs=fast_checks();decl=defs[:defs.index('set_option')].replace('private theorem joinAll','theorem joinAll')
check('OuterBase','import FastCover\n'+ns+decl+'end W40FullCover\n','Generic per-row certified signed mask and logical recombination.')
names=[]
for i in range(15):
    s='import OuterBase\n'+ns
    for pref,pred in [('g','genuine'),('f','rowFast')]:
        s+=f'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\ntheorem {pref}{i} : nodes{i}.all {pred} = true := by decide +kernel\n'
    name='OuterBlock'+str(i);names.append(name);check(name,s+'end W40FullCover\n',f'All 1500 outer cells plus the per-cube true-bit semantics for ten left cubes, group {i}.')
t=a.standalone.read_text();t=t[t.index('theorem cover (passes : Passed)'):]
check('ExactOuter',''.join('import '+n+'\n' for n in names)+ns+defs[defs.index('theorem gAll'):]+t,'Exact upstream H1 statement with the single finite set of 1899 pair validations as its sole hypothesis; all 22500 outer coverage tests linked from fifteen kernel-verified modules.')
