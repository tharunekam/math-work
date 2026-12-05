"""Emit small kernel proofs whose parent types check every intermediate graph state."""
import argparse
from pathlib import Path
from c00_ray_optimum import N, HIGH

ROOT=Path(__file__).resolve().parent

def state(mask,pivot):
    full={i for i in range(13) if mask>>i&1}
    c=full&HIGH
    o=full-HIGH
    edges=[(i,j) for i in full for j in N[i] if j in full and i<j]
    s=(len(c),len(o),sum(i in c and j in c for i,j in edges),
       sum((i in c)!=(j in c) for i,j in edges),sum(i in o and j in o for i,j in edges),
       len(c.intersection(N[pivot])),len(o.intersection(N[pivot])))
    return '(Counts.mk '+' '.join(map(str,s))+')'

def position(pivot,n,mask):
    return 'walk '+str(pivot)+' '+str(n)+' '+str(mask)+' '+state(mask,pivot)

def emit(pivot,target,depth=4,chunk=32):
    assert 0<=pivot<13 and 0<=depth<13 and chunk>=1
    groups=[]
    def states(n,mask):
        if n==depth:
            groups.append(mask)
            return
        i=n-1
        states(i,mask)
        if i!=pivot:
            states(i,mask+(1<<i))
    states(13,0)
    prefix='RayP'+str(pivot).zfill(2)
    target.mkdir(parents=True,exist_ok=True)
    primitives='prelude\nimport RayPolicyKernel\n\nnamespace VegaRayPolicies\n'
    names=[]
    for start in range(0,len(groups),chunk):
        name=prefix+'S'+str(start//chunk).zfill(2); names.append(name)
        text=primitives+'set_option maxRecDepth 65536\nset_option maxHeartbeats 4000000\n'
        for mask in groups[start:start+chunk]:
            text+='theorem '+name_of(pivot,depth,mask)+' : Eq ('+position(pivot,depth,mask)+') true := rfl\n'
        (target/(name+'.lean')).write_text(text+'end VegaRayPolicies\n')
    leaf_owner = {mask: names[index // chunk] for index, mask in enumerate(groups)}
    cut = min(12, depth + 4)
    top_names = {}
    def middle_states(n, mask):
        if n == cut:
            top_names[mask] = prefix + 'G' + str(len(top_names)).zfill(2)
            return
        middle_states(n - 1, mask)
        if n - 1 != pivot:
            middle_states(n - 1, mask + (1 << (n - 1)))
    middle_states(13, 0)

    def write_tree(module, n, mask, boundary, owners, final=False):
        imports = {'RayPolicySteps'}
        lines = []
        def descend(level, current):
            name = name_of(pivot, level, current)
            if level == boundary:
                imports.add(owners[current])
                return name
            i = level - 1
            left = descend(i, current)
            counts = state(current, pivot)
            if i == pivot:
                proof = f'checked_skip {pivot} {i} {current} {counts} rfl {left}'
            else:
                child = current + (1 << i)
                right = descend(i, child)
                inserted = state(child, pivot)
                proof = (f'checked_take_or_skip {pivot} {i} {current} {child} '
                         f'{counts} {inserted} rfl rfl rfl {left} {right}')
            visibility = '' if level == n and not final else 'private '
            lines.append(f'{visibility}theorem {name} : Eq ({position(pivot, level, current)}) true :=\n  {proof}')
            return name
        top = descend(n, mask)
        imports_text = 'prelude\n' + ''.join('import ' + imp + '\n' for imp in sorted(imports))
        if final:
            lines.append(f'theorem pivot{pivot} : Eq (verify {pivot}) true := {top}')
        text = imports_text + '\nnamespace VegaRayPolicies\n' + '\n'.join(lines) + '\nend VegaRayPolicies\n'
        if final:
            text += f'#print axioms VegaRayPolicies.pivot{pivot}\n'
        (target / (module + '.lean')).write_text(text)

    for mask, module in top_names.items():
        write_tree(module, cut, mask, depth, leaf_owner)
    write_tree(prefix, 13, 0, cut, top_names, final=True)
    return names + list(top_names.values()) + [prefix]

def name_of(p,n,m):
    return 'p'+str(p)+'n'+str(n)+'m'+str(m)

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('output',type=Path)
    args.add_argument('--pivot',type=int,action='append')
    args.add_argument('--depth',type=int,default=4)
    args.add_argument('--chunk',type=int,default=32)
    opts=args.parse_args()
    for p in (opts.pivot or list(range(13))):
        print(' '.join(emit(p,opts.output,opts.depth,opts.chunk)))
