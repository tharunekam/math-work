"""Generate the descent step from exact catalogue witnesses and the surviving coloured pair assignments."""
import argparse
from collections import defaultdict
import lzma
from pathlib import Path
import re
import subprocess
import sys
from compact_projection_rows import transform
from emit_bulk_projected import group_pages, render
from emit_joined_parent import render_parent
from emit_projection_cells import conjunction
from emit_six_reroots import emit
from projected_domains import Domains
from split_reduced_masks import split_masks


def rename(text):
    for before, after in (('ProjectionLight','DescentLight'),('ProjectionNumeric','DescentNumeric'),
                          ('ProjectionRoot','DescentRoot')):
        text = text.replace(before,after)
    return re.sub(r'ProjectionR(?=\d)', 'DescentR', text)


def prepare(r, data, raw_rows, keep, decreases, words, encoded, out, shared):
    raw = out/'raw'/str(r)
    light = out/'conditional'/str(r)
    raw.mkdir(parents=True,exist_ok=True)
    all_rows = list(raw_rows)
    live, edges = data.table[r]
    original = [x for x in range(4096) if live>>x&1]
    if set(original) != set(keep) | {x for x,_,_ in decreases}:
        raise ValueError(f'missing original profile at {r}')
    restricted = sum(1<<x for x in keep)
    edge_masks = defaultdict(int, {key:mask&restricted for key,mask in edges.items() if key[0] in keep})
    data.table[r] = restricted,edge_masks
    reduced = []
    for x,c,domain,positive,refs in all_rows:
        if x is None: reduced.append((x,c,domain,positive,refs));continue
        if x not in keep:continue
        target = restricted & ~positive
        chosen = data.compact([(ref,data.bits(*ref)) for ref in refs],target)
        reduced.append((x,c,restricted,positive&restricted,chosen))
    render(data,r,reduced,raw,group_pages(data.groups))
    stem=f'ProjectionR{r}'
    meta=raw/(stem+'Data.lean')
    s=meta.read_text().replace('@[expose] def profiles :', '@[expose] def original : List Profile := ['+
                               ','.join(map(str,original))+']\n@[expose] def profiles :',1)
    meta.write_text(s)
    rows0=raw/(stem+'Rows0.lean');s=rows0.read_text()
    s=s.replace('theorem singles (y : Profile) : y∈profiles','theorem singles (y : Profile) : y∈original',1)
    s=s.replace(' cols correct (by decide) profiles ?_ y',' cols correct (by decide) original ?_ y',1)
    rows0.write_text(s)
    cmd=[sys.executable,str(Path(__file__).with_name('conditional_root.py')),str(r),str(raw),str(light)]
    if shared: cmd.append('--shared-pages')
    subprocess.run(cmd,check=True)
    names=(light/(stem+'.order')).read_text().splitlines()
    for n in names:
        if 'Rows' in n:
            transform(light,n,light)
        source=(light/(n+'.lean')).read_text()
        source=source.replace('(by decide) original ?_ y','elig_row0 original ?_ y')
        if n==f'ProjectionNumeric{r}':
            source=source.replace(f'y∈Erdos132.Coverage.ProjectionRoot.R{r}.profiles',
                                  f'y∈Erdos132.Coverage.ProjectionRoot.R{r}.original',1)
        (out/(rename(n)+'.lean')).write_text(rename(source))
    discharge=f'ProjectionLightDischarge{r}'
    binding = rename((light/(discharge+'.lean')).read_text())
    binding = binding.replace(f'public import DescentNumeric{r}',f'public import DescentLight{r}')
    (out/(rename(discharge)+'.lean')).write_text(binding)

    adj=defaultdict(list)
    for (x,c),mask in edge_masks.items():
        adj[x].extend((y,c) for y in keep if mask>>y&1)
    name=f'DescentJoin{r}'
    join='\n'.join(render_parent(r,encoded,sorted(keep),adj,words))+'\n'
    join=join.replace(f'JoinReplay.R{r}',f'DescentJoin.R{r}')
    (out/(name+'.lean')).write_text(join)
    parts=list(emit(r,sorted(decreases),out))
    split=f'DescentStep{r}'
    cases_name=f'DescentCases{r}'
    cases_ns=f'Erdos132.Coverage.DescentCases.R{r}'
    ns=f'Erdos132.Coverage.DescentStep.R{r}'
    parent_code=sum(int(c)<<(2*i) for i,c in enumerate(encoded[3]))
    code=['module',f'public import DescentR{r}Data','public import ProjectionReducedFinish',f'import {name}']
    code += ['import '+p for p in parts]+['public section',f'namespace {cases_ns}',
             'open Erdos132.Coverage Erdos132.Coverage.ProjectionReducedFinish Erdos132.Coverage.ProjectionDescent',
             'open Erdos132.Coverage.ProjectionRerootCatalog Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin',
             'open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell',
             'set_option maxRecDepth 16384','set_option maxHeartbeats 0']
    if len(parts)*24 < len(decreases):raise ValueError('incomplete descent page inventory')
    es=[];tests=[]
    for j,(x,child,w) in enumerate(sorted(decreases)):
        pn=f'RerootCertificates.R{r}P{j//24}.'
        es.append(pn+f'e{x}')
        tests.append(f'(Bool.and_eq_true_iff.mpr ⟨rfl,{pn}ok{x}⟩)')
    code += ['private def entries : List Entry := ['+','.join(es)+']',
             f'private theorem checked : entries.all (reduces ({r} : Id))=true := '+conjunction(tests),
             f'private theorem covers : DescentRoot.R{r}.original.all (retainedOrDecreases DescentRoot.R{r}.profiles entries)=true := by decide',
             'theorem of_rows',
             f'    (singles : ∀ y : Profile, y ∈ DescentRoot.R{r}.original ∨ Forbidden (graph (extensions false {parent_code} 0 y.val 0)))',
             f'    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x ∈ DescentRoot.R{r}.profiles → y ∈ DescentRoot.R{r}.profiles →',
             f'      ⟨y,c⟩ ∈ DescentRoot.R{r}.adjacency x ∨ Forbidden (graph (extensions true {parent_code} x.val y.val c)))',
             f'    (t : Triple) : Step ({r} : Id) t := by',
             f'  refine ProjectionReducedFinish.step ({r} : Id) DescentRoot.R{r}.original DescentRoot.R{r}.profiles entries',
             f'    DescentRoot.R{r}.adjacency DescentJoin.R{r}.words checked covers ?_ ?_ ?_ t',
             f'  · rw [DescentJoin.R{r}.parent_code]',
             '    exact singles',
             f'  · rw [DescentJoin.R{r}.parent_code]',
             '    exact pairs',
             f'  · rw [DescentJoin.R{r}.parent_code]',
             f'    exact DescentJoin.R{r}.checked',f'end {cases_ns}',f'#print axioms {cases_ns}.of_rows']
    (out/(cases_name+'.lean')).write_text('\n'.join(code)+'\n')
    step=['module',f'public import DescentLight{r}','public import ProjectionReducedFinish',
          f'import DescentNumeric{r}',f'import {cases_name}','public section',f'namespace {ns}',
          'open Erdos132.Coverage Erdos132.Coverage.ProjectionReducedFinish Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin',
          f'variable [hc : DescentLight.R{r}.Cert]','include hc',
          f'theorem step (t : Triple) : Step ({r} : Id) t :=',
          f'  DescentCases.R{r}.of_rows DescentNumeric.R{r}.singles DescentNumeric.R{r}.pairs t',
          f'end {ns}',f'#print axioms {ns}.step']
    (out/(split+'.lean')).write_text('\n'.join(step)+'\n')
    final=f'DescentComplete{r}'
    fns=f'Erdos132.Coverage.DescentComplete.R{r}'
    bound=['module','public import ProjectionReducedFinish',f'import {split}',f'import {rename(discharge)}','public section',f'namespace {fns}',
           'open Erdos132.Coverage.ProjectionReducedFinish Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin',
           f'theorem step (t : Triple) : Step ({r} : Id) t := by',
           f'  letI : DescentLight.R{r}.Cert := DescentLight.R{r}.verified',
           f'  exact DescentStep.R{r}.step t',f'end {fns}',f'#print axioms {fns}.step']
    (out/(final+'.lean')).write_text('\n'.join(bound)+'\n')
    order=[]
    for module in names:
        n=rename(module)
        order.extend(split_masks(out,n) if 'Masks' in n else [n])
    order+=parts+[name,cases_name,split]
    (out/(f'DescentR{r}.order')).write_text('\n'.join(order)+'\n')
    print(f'root {r}: {len(original)} original -> {len(keep)} unresolved profiles, {len(reduced)} arithmetic rows, {len(words)} joined triples')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('projected',type=Path);p.add_argument('rerooted',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--first',type=int,default=0);p.add_argument('--last',type=int,default=5524)
    p.add_argument('--shared-pages',action='store_true')
    a=p.parse_args();src=Path(__file__).resolve().parent
    keep=defaultdict(set);desc=defaultdict(list);words=defaultdict(dict)
    for line in a.rerooted.open():
        rr,xx,kind,*tail=line.split();r=int(rr)
        if not a.first<=r<=a.last: continue
        x=int(xx)
        if kind=='K':keep[r].add(x)
        elif kind=='D':desc[r].append((x,*map(int,tail)))
        else:raise ValueError('unexpected descent record')
    with lzma.open(src/'triangle-witnesses.xz','rt') as f:
        for line in f:
            r,x,y,z,xy,xz,yz,w=map(int,line.split())
            if a.first<=r<=a.last and all(t in keep[r] for t in (x,y,z)):words[r][x,y,z,xy,xz,yz]=w
    models=[s.split() for s in (src/'models.tsv').read_text().splitlines()]
    data=Domains(src);a.output.mkdir(parents=True,exist_ok=True)
    data.run(a.projected,lambda r,rows:prepare(r,data,rows,keep[r],desc[r],words[r],models[r],a.output,a.shared_pages),a.first,a.last)


if __name__=='__main__':main()
