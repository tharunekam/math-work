"""Collect row orders from the original W632 canonicalizer for independent kernel checks."""
from pathlib import Path
import argparse,hashlib,json,subprocess,tempfile
from collections import Counter

def canonicalizer(source):
    origin=source.read_bytes()
    blob=hashlib.sha1(b'blob '+str(len(origin)).encode()+b'\0'+origin).hexdigest()
    if blob!='142afa1a4321b48c4c8416ea3bedc087cf9ecc78':
        raise ValueError('incorrect W632 enumerator object')
    code=origin.decode().split('function complete(blocks) {')[0]
    assert code.count('let witness = null;')==code.count('witness = tuple.map(')==1
    code=code.replace('let witness = null;','let witness = null; let selectedOrder = null;')
    code=code.replace('witness = tuple.map(', 'selectedOrder = tuple.map(i => blocks[i]);\n        witness = tuple.map(')
    code=code.replace('return [best, witness];','return [best, witness, selectedOrder];')
    return code+'''
import { writeFileSync } from 'node:fs';
let parents=[[]];
for (let depth=1; depth<=Number(process.argv[2]); depth++) {
  const models=new Map(), all=[];
  for(const p of parents) {
    const edges=[];
    for(const child of extensions(p)) {
      const [id,model,order]=canonical(child);
      if(models.has(id) && models.get(id).join(',')!==model.join(',')) throw Error('inconsistent representative');
      models.set(id,model); edges.push([child.at(-1),order]);
    }
    all.push([p,edges]);
  }
  parents=[...models.values()];
  writeFileSync(process.argv[3]+'/rank-'+depth+'.json',JSON.stringify({models:parents,parents:all}));
  console.log(depth,all.length,parents.length,all.reduce((n,[_,xs])=>n+xs.length,0));
}
'''

def natlist(xs):return '['+','.join(map(str,xs))+']'

def lean_source(depth,model):
    order=lambda e:'⟨'+str(e[0])+','+natlist(e[1])+'⟩'
    mod='E19CensusDepth'+str(depth)
    lines=['import E19LayerWitness','', 'namespace '+mod, 'open E19LayerWitness',
           'set_option maxRecDepth 80000','set_option maxHeartbeats 0',
           'def models : List (List Nat) := [', ',\n'.join('  '+natlist(row) for row in model['models']), ']']
    for idx,(p,edges) in enumerate(model['parents']):
        lines += ['def edges'+str(idx)+' : List Edge := [',',\n'.join('  '+order(e) for e in edges),']',
                  'theorem parent'+str(idx)+' : checked '+natlist(p)+' models edges'+str(idx)+' = true := by decide +kernel',
                  '#print axioms parent'+str(idx)]
    lines+=['end '+mod,'']
    return '\n'.join(lines)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('original',type=Path);ap.add_argument('out',type=Path);ap.add_argument('depth',type=int)
    args=ap.parse_args()
    if not 1<=args.depth<=5:ap.error('expected 1 to 5 computational layers')
    args.out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        script=Path(tmp)/'collect.mjs';script.write_text(canonicalizer(args.original))
        subprocess.run(['node',str(script),str(args.depth),str(args.out.resolve())],check=True)
    for d in range(1,args.depth+1):
        data=json.loads((args.out/f'rank-{d}.json').read_bytes())
        (args.out/f'E19CensusDepth{d}.lean').write_text(lean_source(d,data))
