"""Emit normalized geometric mask groups and a kernel-checked all-group certificate."""
import argparse
import lzma
from collections import defaultdict
from pathlib import Path


def conjunction(names):
    term = 'rfl'
    for n in reversed(names):
        term = f'Bool.and_eq_true_iff.mpr ⟨{n}, {term}⟩'
    return term


def read_groups(path):
    groups = defaultdict(list)
    with lzma.open(path,'rt') as lines:
        for line in lines:
            tag,*nums = line.split()
            k,base,*rest = map(int,nums)
            if tag == 'S':
                y,w = rest
                key = (k,False,base,0,0)
            elif tag == 'P':
                x,c,y,w = rest
                key = (k,True,base,x,c)
            else:
                raise ValueError('invalid stage')
            groups[key].append((y,w))
    return sorted(groups.items())


def emit_group(key,values,gno):
    k,pair,base,x,c = key
    boolean = str(pair).lower()
    prefix = f'⟨{k},{boolean},{base},{x},{c}⟩'
    bits = sum(1<<y for y,_ in values)
    if len({y for y,_ in values}) != len(values):
        raise ValueError('duplicate cell bit')
    code=[]
    for i,(y,w) in enumerate(values):
        a,b = (x,y) if pair else (y,0)
        code.extend([
            f'@[expose] def c{gno}_{i} : Cell := ⟨{k},{boolean},{base},{a},{b},{c},{w}⟩',
            f'theorem ok{gno}_{i} : (check c{gno}_{i} && decide (key c{gno}_{i} = ({prefix} : Key))) = true := by decide',
        ])
    code.extend([
        f'@[expose] def g{gno} : Group := ⟨{prefix},{bits},[' +
        ', '.join(f'c{gno}_{i}' for i in range(len(values))) + ']⟩',
        f'theorem good{gno} : good g{gno} = true := by',
        '  apply Bool.and_eq_true_iff.mpr',
        '  constructor',
        '  · exact '+conjunction([f'ok{gno}_{i}' for i in range(len(values))]),
        '  · decide',
    ])
    return code


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cells',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--shards',type=int,default=8)
    p.add_argument('--index',type=int)
    p.add_argument('--page',type=int)
    a=p.parse_args()
    groups=read_groups(a.cells)
    pages=[];current=[];weight=0
    for g,(_,values) in enumerate(groups):
        if current and (weight+len(values)>90 or len(current)>=16):
            pages.append((current,weight));current=[];weight=0
        current.append(g);weight+=len(values)
    if current:pages.append((current,weight))
    assigned=[[] for _ in range(a.shards)];loads=[0]*a.shards
    for p in sorted(range(len(pages)),key=lambda p:-pages[p][1]):
        s=min(range(a.shards),key=loads.__getitem__);assigned[s].append(p);loads[s]+=pages[p][1]
    out=a.out;out.mkdir(parents=True,exist_ok=True)
    for s,ps in enumerate(assigned):
        if a.index is not None and s!=a.index:continue
        for number in sorted(ps):
            if a.page is not None and number!=a.page:continue
            gs=pages[number][0]
            ns=f'Erdos132.Coverage.ProjectionPages.P{number}'
            src=['module','public import ProjectionGroup','public section',f'namespace {ns}',
                 'open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup',
                 'set_option maxRecDepth 16384','set_option exponentiation.threshold 4096',
                 'set_option maxHeartbeats 0']
            for g in gs:src.extend(emit_group(*groups[g],g))
            src.extend(['@[expose] def groups : List Group := ['+', '.join('g'+str(g) for g in gs)+']',
                        'theorem checked : groups.all good = true := '+conjunction(['good'+str(g) for g in gs]),
                        f'end {ns}',f'#print axioms {ns}.checked'])
            (out/f'ProjectionPage{number}.lean').write_text('\n'.join(src)+'\n')
        if a.page is None:
            ns=f'Erdos132.Coverage.ProjectionShards.S{s}'
            src=['module']+[f'public import ProjectionPage{n}' for n in sorted(ps)]
            src.extend(['public section',f'namespace {ns}',
                        'open Erdos132.Coverage.ProjectionGroup Erdos132.Coverage.ProjectionPages',
                        'set_option maxRecDepth 16384',
                        '@[expose] def pages : List (List Group) := ['+', '.join(f'P{n}.groups' for n in sorted(ps))+']',
                        'theorem checked : pages.flatten.all good = true :=',
                        '  checked_flatten pages ('+conjunction([f'P{n}.checked' for n in sorted(ps)])+')',
                        f'end {ns}',f'#print axioms {ns}.checked'])
            (out/f'ProjectionShard{s}.lean').write_text('\n'.join(src)+'\n')
    src=['module']+[f'public import ProjectionShard{i}' for i in range(a.shards)]
    src.extend(['public section','namespace Erdos132.Coverage.ProjectionAll',
                'open Erdos132.Coverage.ProjectionGroup Erdos132.Coverage.ProjectionShards',
                'set_option maxRecDepth 32768','set_option maxHeartbeats 0',
                '@[expose] def slabs : List (List Group) := ['+', '.join(f'S{i}.pages.flatten' for i in range(a.shards))+']',
                'theorem checked : slabs.flatten.all good = true :=',
                '  checked_flatten slabs ('+conjunction([f'S{i}.checked' for i in range(a.shards)])+')',
                'theorem group_count : slabs.flatten.length = 718 := by rfl',
                'theorem cell_count : (slabs.flatten.map (fun g => g.cells.length)).sum = 7848 := by rfl',
                'end Erdos132.Coverage.ProjectionAll','#print axioms Erdos132.Coverage.ProjectionAll.checked',
                '#print axioms Erdos132.Coverage.ProjectionAll.cell_count'])
    (out/'ProjectionAll.lean').write_text('\n'.join(src)+'\n')
    print(f'{len(groups)} masks, {sum(len(v) for _,v in groups)} geometric cells, {len(pages)} pages')


if __name__=='__main__':main()
