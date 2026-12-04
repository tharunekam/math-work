"""Build the exact case split and (once available) its 150-leaf specialization."""
import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('forest', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--bindings', type=Path, help='write the final leaf applications')
    args = parser.parse_args()
    forest = json.loads(args.forest.read_bytes())
    nodes, roots = forest['nodes'], forest['roots']
    triples = list(combinations(range(16), 3))
    binding = 'h : Fin 16 → Fin 16 → Fin 16 → Bool'
    def atom(i):
        a,b,c = triples[abs(i)-1]
        return f'h {a} {b} {c}'
    def premise(lit):
        return f'{atom(lit)} = {"true" if lit > 0 else "false"}'
    seen, leaves = set(), []
    def visit(key, path, parent, depth):
        node = nodes[key]
        assert key not in seen and node['parent'] == parent and node['units'] == path
        seen.add(key)
        indent = '  ' * (depth+1)
        if node['status'] == 'solved':
            leaves.append(key)
            return 'leaf'+key[1:]+' '+' '.join(f's{i}' for i in range(depth))
        assert node['status'] == 'split'
        v = node['split_variable']
        assert 1 <= v <= len(triples) and all(abs(k) != v for k in path)
        assert node['variable_semantics'] == {'kind':'orientation','indices':list(triples[v-1])}
        children = {nodes[k]['units'][-1]:k for k in node['children']}
        assert set(children) == {v,-v}
        return split(v, depth, visit(children[v],path+[v],key,depth+1),
                     visit(children[-v],path+[-v],key,depth+1))
    def split(v, depth, yes, no):
        pad='  '*(depth+1)
        return f'divide ({atom(v)})\n{pad}(fun s{depth} => {yes})\n{pad}(fun s{depth} => {no})'
    paths = [[557,541],[557,-541],[-557,457],[-557,-457]]
    assert len(roots)==4
    terms = [visit(k,p,None,2) for k,p in zip(roots,paths)]
    root=split(557,0,split(541,1,*terms[:2]),split(457,1,*terms[2:]))
    assert seen == set(nodes) and len(leaves) == 150
    ordered=sorted(leaves)
    source=['import Init','', 'namespace W40Cover','',
      'private theorem divide {P : Prop} (b : Bool) (yes : b = true → P)',
      '    (no : b = false → P) : P := by',
      '  cases b with','  | false => exact no rfl','  | true => exact yes rfl','',
      'set_option maxRecDepth 8192 in',f'theorem cover ({binding}) (P : Prop)']
    for k in ordered:
        premises = ' → '.join(premise(l) for l in nodes[k]['units'])
        source.append(f'    (leaf{k[1:]} : {premises} → P)')
    source.extend(['    : P :=', '  '+root, '', 'end W40Cover','','#print axioms W40Cover.cover',''])
    args.output.write_text('\n'.join(source))
    if args.bindings:
        # Body intended after imports and definitions for genuine completed leaf theorems.
        args.bindings.write_text('  exact W40Cover.cover h (W40Coloring.Outcome h)\n'+'\n'.join(
            f'    (W40LeafSemantic.{k} h hp h67 h78 hl hr)' for k in ordered)+'\n')
    print(json.dumps(dict(source_sha256=hashlib.sha256(args.output.read_bytes()).hexdigest(),
                          tree_sha256=hashlib.sha256(args.forest.read_bytes()).hexdigest(),
                          splits=3+len(nodes)-len(leaves),leaf_count=len(ordered),
                          distinct_orientation_variables=len(set(abs(l) for k in leaves for l in nodes[k]['units'])))))
if __name__ == '__main__':
    main()
