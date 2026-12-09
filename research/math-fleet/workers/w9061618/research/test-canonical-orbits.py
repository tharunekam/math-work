"""Compare first minimizing keys, representatives and witnesses to two independent exhaustive checks."""
import argparse
import importlib.util
import json
from pathlib import Path
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('original',type=Path)
parser.add_argument('ranks',type=Path)
parser.add_argument('output',type=Path)
args=parser.parse_args()
here=Path(__file__).resolve().parent
out=args.output.resolve()
out.mkdir(exist_ok=True,parents=True)
spec=importlib.util.spec_from_file_location('original',here/'make-census-edges.py')
capture=importlib.util.module_from_spec(spec);spec.loader.exec_module(capture)
src=capture.canonicalizer(args.original).split('import { writeFileSync }')[0]
original=src.replace('function canonical(blocks)','function exhaustive(blocks)')
i=src.index('function canonical(blocks)')
fast=src[i:].replace('  let best = null;','  return canonicalLargeOrbit(blocks,supports,inc,groups);\n  let best = null;')
driver="""
import {readFileSync} from 'node:fs';
let tested=0;
for (let depth=1;depth<=6;depth++) {
  const {parents}=JSON.parse(readFileSync(process.argv[2]+'/rank-'+depth+'.json'));
  for (const [parent] of parents) for (const child of extensions(parent)) {
    if (JSON.stringify(exhaustive(child))!==JSON.stringify(canonical(child))) throw Error(JSON.stringify(child));
    tested++;
  }
}
const example=[41,81,290,324,138,532,1048,672,1216,1792,7];
const [key,rows,firstOrder]=canonical(example);
console.log(JSON.stringify({tested,key:[...key].map(c=>c.charCodeAt(0)),rows,order:firstOrder}));
"""
js=out/'compare.mjs'
js.write_text(original+(here/'canonical-large-orbit.js').read_text()+fast+driver)
got=json.loads(subprocess.check_output(['node',str(js),str(args.ranks.resolve())]))
assert got['tested']==15542
native=out/'exhaustive-eleven'
subprocess.run(['c++','-std=c++17','-O3',str(here/'check-symmetric-eleven.cpp'),'-o',str(native)],check=True)
independent=json.loads(subprocess.check_output([str(native)]))
assert independent['orders']==39916800
assert (got['key'],got['order'])==(independent['key'],independent['order'])
record={'independent_small':got,'full_regular_child':independent}
(out/'comparison.json').write_text(json.dumps(record,indent=2)+'\n')
print('15542 original transition witnesses and all 39916800 symmetric row orders verified')
