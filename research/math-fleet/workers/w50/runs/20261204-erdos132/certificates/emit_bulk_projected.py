"""Emit bounded, dependency-ordered Lean modules for canonical cylinder coverage.

The 118 globally checked group pages and the compiled column core are shared
by all roots. A root stores at most 32 proved masks or 32 row proofs per
generated module. Every geometry, old prefix, first profile and union equation
is checked by Lean from its actual data.
"""
import argparse
from pathlib import Path

from projected_domains import Domains


def group_pages(groups):
    page, weight, count=0,0,0
    out={}
    for g,(_,cells) in enumerate(groups):
        if count and (weight+len(cells)>90 or count>=16):
            page+=1;weight=0;count=0
        out[g]=page;weight+=len(cells);count+=1
    return out


def chunks(values,size):
    for start in range(0,len(values),size):yield start//size,values[start:start+size]


def write(out,name,namespace,imports,body,exports=()):
    prefix=['module']+['public import '+key for key in dict.fromkeys(imports)]
    prefix += ['public section',f'namespace {namespace}',
               'open Erdos132.Coverage Erdos132.Coverage.ProjectionGroup Erdos132.Coverage.ProjectionCell',
               'open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionRegions',
               'open Erdos132.Coverage.ProfileMask Erdos132.Coverage.TriangleJoin Erdos132.Coverage.AllProfileColumns',
               'set_option maxHeartbeats 0','set_option exponentiation.threshold 4096','set_option maxRecDepth 16384']
    (out/(name+'.lean')).write_text('\n'.join(prefix+body+[f'end {namespace}']+
                                              [f'#print axioms {namespace}.{v}' for v in exports])+'\n')


def render(data,root,row_iter,out,homes):
    rows=list(row_iter)
    refs=sorted({ref for r in rows for ref in r[-1]})
    slots={r:i for i,r in enumerate(refs)}
    parent=sum(int(c)<<(2*i) for i,c in enumerate(data.models[root]))
    ns=f'Erdos132.Coverage.ProjectionRoot.R{root}'
    stem=f'ProjectionR{root}'
    meta=stem+'Data'
    order=[meta]
    live,edges=data.table[root]
    ps=[i for i in range(4096) if live>>i&1]
    body=['@[expose] def profiles : List Profile := ['+','.join(map(str,ps))+']',
          '@[expose] def adjacency (p : Profile) : List Edge := match p.val with']
    for x in ps:
        ys=sorted((y,c) for c in range(4) for y in ps if edges[x,c]>>y&1)
        if ys:body.append(f'  | {x} => ['+','.join(f'⟨{y},{c}⟩' for y,c in ys)+']')
    body.append('  | _ => []')
    write(out,meta,ns,['ProjectionCovered','AllProfileColumns'],body)
    for n,page in chunks(refs,32):
        pages=sorted({homes[g] for g,_,_ in page})
        body=[f'open Erdos132.Coverage.ProjectionPages.P{p}' for p in pages]
        for ref in page:
            g,placement,palette=ref;k,pair,*_=data.groups[g][0];i=slots[ref]
            body.extend([f'@[expose] def ref{i} : Slot {str(pair).lower()} {parent} :=',
                         f'  ⟨g{g},decoded {k} {placement} {palette},rfl,good{g},by unfold ProjectionPrefix.Static; decide⟩',
                         f'theorem mask{i} : blocked cols ref{i} = {data.bits(*ref)} := by',
                         f'  change region g{g} (decoded {k} {placement} {palette}) 4096 cols = _',
                         '  rfl'])
        name=stem+f'Masks{n}'
        write(out,name,ns,[meta]+[f'ProjectionPage{p}' for p in pages],body,
              [f'mask{slots[page[-1]]}'])
        order.append(name)
    all_rows=[]
    for n,page in chunks(rows,32):
        body=[]
        needed=set()
        for offset,(x,c,domain,pos,refs) in enumerate(page):
            no=n*32+offset;stage=x is not None;rs=[slots[ref] for ref in refs]
            needed.update(i//32 for i in rs)
            full=0
            for ref in refs:full|=data.bits(*ref)
            names=', '.join(f'ref{i}' for i in rs)
            body.extend([f'@[expose] def row{no} : List (Slot {str(stage).lower()} {parent}) := [{names}]',
                         f'theorem union{no} : unionMask (blocked cols) row{no} = {full} := by'])
            expr='0'
            for i in reversed(rs):expr=f'blocked cols ref{i} ||| ({expr})'
            body.append(f'  change ({expr}) = {full}')
            body.append(('  rw ['+', '.join(f'mask{i}' for i in dict.fromkeys(rs))+'] <;> rfl') if rs else '  rfl')
            if not stage:
                body.extend([f'theorem singles (y : Profile) : y∈profiles ∨ Forbidden',
                             f'    (graph (extensions false {parent} 0 y.val 0)) := by',
                             f'  apply single row{no} cols correct (by decide) profiles ?_ y',
                             f'  rw [union{no}] <;> rfl'])
                last='singles'
            else:
                last=f'pairs{x}_{c}'
                body.extend([f'theorem {last} (y : Profile) (hy : y∈profiles) :',
                             f'    ⟨y,{c}⟩∈adjacency {x} ∨ Forbidden (graph (extensions true {parent} {x} y.val {c})) := by',
                             f'  apply pairRow row{no} cols correct {x} {c} (by decide) profiles (adjacency {x}) ?_ y hy',
                             f'  rw [union{no}] <;> rfl'])
        name=stem+f'Rows{n}'
        write(out,name,ns,[meta]+[stem+f'Masks{k}' for k in sorted(needed)],body,[last])
        order.append(name);all_rows.append(name)
    body=[f'theorem pairs (x y : Profile) (c : Fin 4) (hx : x∈profiles) (hy : y∈profiles) :',
          f'    ⟨y,c⟩∈adjacency x ∨ Forbidden (graph (extensions true {parent} x.val y.val c)) := by',
          '  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at hx']
    if ps:
        body += ['  have hc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega',
                 '  rcases hx with '+' | '.join(['rfl']*len(ps))]
        for x in ps:
            body.append('  · rcases hc with rfl | rfl | rfl | rfl')
            for c in range(4):body.append(f'    · exact pairs{x}_{c} y hy')
    else:body[-1]='  exact (List.not_mem_nil hx).elim'
    write(out,stem,ns,all_rows,body,['singles','pairs'])
    order.append(stem)
    (out/(stem+'.order')).write_text('\n'.join(order)+'\n')
    return len(order)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cover',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--first',type=int,default=0);p.add_argument('--last',type=int,default=5524)
    a=p.parse_args();data=Domains(Path(__file__).resolve().parent);homes=group_pages(data.groups)
    a.output.mkdir(parents=True,exist_ok=True)
    counts=[0,0]
    def emit(root,rows):
        counts[1]+=render(data,root,rows,a.output,homes);counts[0]+=1
    data.run(a.cover,emit,a.first,a.last)
    print('roots and bounded Lean modules:',*counts)


if __name__=='__main__':main()
