"""Collect row orders from the original W632 canonicalizer for independent kernel checks."""
from pathlib import Path
import argparse,hashlib,json,subprocess,tempfile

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

def lean_modules(depth, data):
    prefix = f'E19CensusDepth{depth}'
    models_name = prefix + 'Models'
    parents = data['parents']
    def module(imports, body):
        return '\n'.join([*('import '+name for name in imports), '', 'namespace '+prefix,
            'open E19LayerWitness', 'set_option maxRecDepth 80000',
            'set_option maxHeartbeats 0', *body, 'end '+prefix, ''])
    yield models_name, module(['E19LayerWitness'], [
        'def models : List (List Nat) := [',
        ',\n'.join('  '+natlist(row) for row in data['models']), ']'])
    names = []
    for i, (parent, edges) in enumerate(parents):
        name = f'{prefix}Parent{i}'
        names.append(name)
        yield name, module([models_name], [
            f'def edges{i} : List Edge := [',
            ',\n'.join('  ⟨'+str(mask)+','+natlist(order)+'⟩' for mask,order in edges), ']',
            f'theorem parent{i} : checked {natlist(parent)} models edges{i} = true := by decide +kernel',
            f'#print axioms parent{i}'])
    remaining = 'true'
    for i in range(len(parents)-1, -1, -1):
        remaining = f'(checked {natlist(parents[i][0])} models edges{i} && {remaining})'
    previous = f'E19CensusDepth{depth-1}'
    imports = names + ([previous+'Models'] if depth>1 else [])
    expected = previous+'.models' if depth>1 else '[[]]'
    yield prefix, module(imports, ['def sources : List (List Nat × List Edge) := [',
        ',\n'.join(f'  ({natlist(parent)},edges{i})' for i,(parent,_) in enumerate(parents)), ']',
        f'theorem source_rows : sources.map Prod.fst = {expected} := rfl',
        'theorem allChecked : sources.all (fun a => checked a.1 models a.2) = true := by',
        f'  change {remaining} = true',
        '  simp only ['+', '.join('parent'+str(i) for i in range(len(parents)))+', Bool.true_and]',
        f'theorem layer_covers (p : List Nat) (hp : p ∈ ({expected} : List (List Nat)))',
        '    (m : Nat) (hm : m ∈ candidates p) :',
        '    ∃ rows ∈ models, E19Unordered.Equivalent 12 (m :: p) rows := by',
        '  rw [← source_rows] at hp',
        '  obtain ⟨a,member,rfl⟩ := List.mem_map.mp hp',
        '  exact covers (List.all_eq_true.mp allChecked a member) hm',
        '#print axioms source_rows', '#print axioms allChecked', '#print axioms layer_covers'])
def induction_modules(limit, out):
    prefix = 'E19CensusDepth'
    entry_modules = []
    for depth in range(1,limit+1):
        layer = prefix+str(depth)
        name = layer+'Entries'
        entry_modules.append(name)
        expected = prefix+str(depth-1)+'.models' if depth>1 else '[[]]'
        lines = [f'import {layer}', 'import E19CensusAdvance', f'namespace {layer}',
            'open E19LayerWitness E19CensusAdvance', 'set_option maxRecDepth 80000',
            'set_option maxHeartbeats 0',
            'theorem regular_sources : sources.all (fun a => regular a.1) = true := by decide +kernel',
            f'theorem entry (p : List Nat) (hp : p ∈ ({expected} : List (List Nat))) :',
            '    ∃ es, regular p = true ∧ checked p models es = true := by',
            '  rw [← source_rows] at hp',
            '  obtain ⟨a,member,rfl⟩ := List.mem_map.mp hp',
            '  exact ⟨a.2,List.all_eq_true.mp regular_sources a member,List.all_eq_true.mp allChecked a member⟩',
            '#print axioms regular_sources', '#print axioms entry', 'end '+layer, '']
        (out/(name+'.lean')).write_text('\n'.join(lines))
    mod = 'E19CensusFirst'+str(limit)
    lines = [*('import '+name for name in entry_modules), 'import E19CensusInduction',
        'namespace '+mod, 'open E19Unordered E19CensusInduction',
        'def catalog : Nat → List (List Nat)', '  | 0 => [[]]',
        *[f'  | {d} => {prefix}{d}.models' for d in range(1,limit+1)], '  | _ => []',
        'theorem covers {rows : List Nat} (legal : Legal rows) (distinct : rows.Nodup)',
        f'    (short : rows.length ≤ {limit}) : ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by',
        f'  apply represented catalog {limit} (by decide) ?_ legal distinct short',
        '  intro i hi p member', '  match i with',
        *[f'  | {d} => exact {prefix}{d+1}.entry p member' for d in range(limit)],
        f'  | n + {limit} => omega', '#print axioms covers', 'end '+mod, '']
    (out/(mod+'.lean')).write_text('\n'.join(lines))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('original',type=Path);ap.add_argument('out',type=Path);ap.add_argument('depth',type=int)
    ap.add_argument("--edges-only", action="store_true",
                    help="Collect original witnesses without writing Lean source modules")
    args=ap.parse_args()
    if not 1<=args.depth<=11:ap.error('expected 1 to 11 computational layers')
    args.out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        script=Path(tmp)/'collect.mjs';script.write_text(canonicalizer(args.original))
        subprocess.run(['node',str(script),str(args.depth),str(args.out.resolve())],check=True)
    if args.edges_only: raise SystemExit(0)
    for d in range(1,args.depth+1):
        data=json.loads((args.out/f'rank-{d}.json').read_bytes())
        for name, source in lean_modules(d,data):
            (args.out/(name+'.lean')).write_text(source)
    induction_modules(args.depth, args.out)
