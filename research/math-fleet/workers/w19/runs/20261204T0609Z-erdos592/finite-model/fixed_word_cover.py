"""Generate Lean event words for finite height-three paired gap profiles.

The Python construction proposes certificates. W19ExactWord.accepts and
its kernel-checked soundness theorem establish their mathematical validity.
"""
import itertools
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTIER = HERE if (HERE/'height_schedule.py').is_file() else HERE.parent/'frontier'
sys.path.insert(0, str(FRONTIER))
from height_schedule import ROLES, solve, verify

READERS = {1: '.first', 2: '.second', 3: '.both'}
OWNERS = ['.a', '.b', '.c']


def tree_and_paths(events):
    tree = []
    paths = []
    for index, (mask, gap) in enumerate(events):
        if index == 0 or gap == 3:
            tree.append([])
        if index == 0 or gap >= 2:
            tree[-1].append([])
        tree[-1][-1].append(mask)
        paths.append((len(tree)-1, len(tree[-1])-1, len(tree[-1][-1])-1))
    return tree, paths


def mask_of(node):
    if isinstance(node, int):
        return node
    result = 0
    for child in node:
        result |= mask_of(child)
    return result


def digits(tree, side):
    keep = lambda node: bool(mask_of(node) & (1 << side))
    top = [child for child in tree if keep(child)]
    result = [len(top)]
    for child in top:
        blocks = [block for block in child if keep(block)]
        result.append(len(blocks)-1)
        for block in blocks:
            result.append(sum(keep(leaf) for leaf in block)-1)
    return tuple(result)


def layers(tree, path):
    answer = []
    for idx in path:
        node = tree[idx]
        tail = '[' + ','.join(READERS[mask_of(x)] for x in tree[idx+1:]) + ']'
        answer.append((READERS[mask_of(node)], tail))
        tree = node
    return answer


def proposal(hx, hy):
    schedule, _ = solve(hx, hy, height=3)
    if schedule is None:
        return None
    verify(hx, hy, 3, schedule)
    by_owner = [[(mask,gap) for o,mask,gap in schedule if o==owner] for owner in range(3)]
    views = [tree_and_paths(events) for events in by_owner]
    left = digits(views[0][0], 0)
    right = digits(views[2][0], 0)
    for owner, (tree, _) in enumerate(views):
        for local, (_, side) in enumerate(ROLES[owner]):
            assert digits(tree, local) == (left, right)[side]
    seen, clocks, events = [0]*3, [0]*3, []
    end = 2*len(hx)+1
    for owner, mask, gap in schedule:
        tree, paths = views[owner]
        route = layers(tree, paths[seen[owner]])
        if not seen[owner]:
            (t,ts), (u,us), (v,vs) = route
            command = f'.fresh {t} {ts} (.down {u} {us} (.down {v} {vs} .stay))'
        else:
            descents = route[len(route) - (gap-1):]
            command = '.again [' + ','.join(f'({r},{siblings})' for r,siblings in descents) + ']'
        events.append(f'⟨{OWNERS[owner]},{READERS[mask]},{command}⟩')
        seen[owner] += 1
        for local, (pair, _) in enumerate(ROLES[owner]):
            if mask & (1 << local):
                clocks[pair] += 1
        if clocks[1:] == [end,end] and seen[2] == len(by_owner[2]):
            break
    assert clocks[1:] == [end,end]
    return left, right, events


def lean_list(values):
    return '['+','.join(map(str,values))+']'


def main():
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--cuts',type=int,required=True)
    parser.add_argument('--module',required=True)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    if not 2<=args.cuts<=4 or not args.module.isalnum() or not args.module.startswith('W19'):
        parser.error('Expected 2–4 left cuts and a W19 module name')
    lines=['/- SPDX-License-Identifier: Apache-2.0','Finite physical event certificates generated from all ternary adjacent-gap profiles',
           f'with {args.cuts} left and {args.cuts-1} right leaves, and rechecked by Lean.','-/','import W19ExactWord',
           'namespace '+args.module,'open W19ExactBoard W19ExactWord W19ExactChoices W19ExactFinish W19GlobalTurns',
           'abbrev Entry := List ℕ × List ℕ × List Event','']
    names=[]; keys=set(); word_sizes=[]
    for profile in itertools.product(range(1,4),repeat=2*args.cuts-3):
        hx,hy=profile[:args.cuts-1],profile[args.cuts-1:]
        p=proposal(hx,hy)
        if p is None: raise ValueError(f'missing schedule for {hx,hy}')
        left,right,events=p
        assert (left,right) not in keys
        keys.add((left,right))
        name='profile'+''.join(map(str,profile))
        names.append(name);word_sizes.append(len(events))
        lines.extend([f'private def {name} : Entry :=',
                      f'  ({lean_list(left)},{lean_list(right)},',
                      '   ['+',\n    '.join(events)+'])',''])
    if args.cuts < 4:
        lines.extend(['def entries : List Entry := '+lean_list(names),
                      f'theorem size : entries.length={len(names)} := rfl',
                      'theorem checked : entries.all (fun e => accepts e.1 e.2.1 e.2.2)=true := rfl'])
    else:
        lines.extend(['private structure Chunk (n : ℕ) where',
                      '  items : List Entry','  size : items.length=n',
                      '  valid : items.all (fun e => accepts e.1 e.2.1 e.2.2)=true',
                      'private def join {m n : ℕ} (a : Chunk m) (b : Chunk n) : Chunk (m+n) :=',
                      '  ⟨a.items++b.items,by rw [List.length_append,a.size,b.size],',
                      '    by rw [List.all_append,a.valid,b.valid]; rfl⟩'])
        groups=[]
        for n in range(0,len(names),9):
            group=f'group{n//9}'
            groups.append(group)
            lines.extend([f'private def {group} : Chunk {len(names[n:n+9])} :=',
                          '  ⟨'+lean_list(names[n:n+9])+',rfl,rfl⟩'])
        while len(groups)>1:
            groups=[f'(join {groups[i]} {groups[i+1]})' if i+1<len(groups) else groups[i] for i in range(0,len(groups),2)]
        lines.extend([f'private def allProfiles : Chunk {len(names)} := '+groups[0],
                      'def entries : List Entry := allProfiles.items',
                      f'theorem size : entries.length={len(names)} := allProfiles.size',
                      'theorem checked : entries.all (fun e => accepts e.1 e.2.1 e.2.2)=true := allProfiles.valid'])
    lines+=[
            'theorem triangle (g : Family) (mem : ∃ e ∈ entries, e.1=g.leftRecord ∧ e.2.1=g.rightRecord)',
            '    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by',
            '  obtain ⟨e,he,hl,hr⟩ := mem',
            '  have ok := List.all_eq_true.mp checked e he',
            '  exact certificate g e.2.2 (by simpa only [hl,hr] using ok) floor win',
            'end '+args.module,'']
    args.output.write_text('\n'.join(lines))
    print(f'{args.module}: {len(names)} distinct record pairs; witness lengths {min(word_sizes)}–{max(word_sizes)}')


if __name__=='__main__':
    main()
