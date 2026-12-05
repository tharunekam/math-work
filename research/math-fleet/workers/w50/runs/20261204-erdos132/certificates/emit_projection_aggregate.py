"""Connect every generated complete root to its identical verified terminal-join entry."""
import argparse
from collections import Counter
import json
import lzma
from pathlib import Path


def layout(folder,count):
    ids=set(json.loads((folder/'relaxed-nine-selected.json').read_text())['chosen_ids'])
    roots=[int(r[0]) for r in (s.split() for s in (folder/'models.tsv').read_text().splitlines())
           if int(r[2])==6 and int(r[0]) not in ids]
    weights=Counter()
    with lzma.open(folder/'triangle-witnesses.xz','rt') as lines:
        for s in lines:weights[int(s.split(' ',1)[0])]+=1
    pages=[];page=[];weight=0
    for r in roots:
        w=weights[r]+1
        if page and (len(page)>=24 or weight+w>120):
            pages.append((page,weight));page=[];weight=0
        page.append(r);weight+=w
    if page:pages.append((page,weight))
    buckets=[[] for _ in range(count)];loads=[0]*count
    for j in sorted(range(len(pages)),key=lambda j:-pages[j][1]):
        s=min(range(count),key=loads.__getitem__);buckets[s].append(j);loads[s]+=pages[j][1]
    return pages,buckets


def chain(terms):
    t='on_nil'
    for name in reversed(terms):t=f'on_cons {name} ({t})'
    return t


def write(out,basename,ns,imports,lines,thm,proof_imports=()):
    src=['module']+['public import '+i for i in imports]+['import '+i for i in proof_imports]+['public section',f'namespace {ns}',
         'open Erdos132.Coverage Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProjectionFinish',
         'open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell',
         'open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded',
         'set_option maxRecDepth 16384','set_option maxHeartbeats 0']+lines+[f'end {ns}',f'#print axioms {ns}.{thm}']
    (out/(basename+'.lean')).write_text('\n'.join(src)+'\n')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path);p.add_argument('--page',type=int);p.add_argument('--shards',type=int,default=12);p.add_argument('--root',type=int)
    a=p.parse_args();out=a.out;out.mkdir(parents=True,exist_ok=True)
    pages,buckets=layout(Path(__file__).resolve().parent,a.shards)
    for n,(roots,_) in enumerate(pages):
        if a.page is not None and n!=a.page:continue
        if a.root is not None and a.root not in roots:continue
        if a.root is not None:roots=[a.root]
        lines=[];page=f'JoinPages.P{n}'
        for root in (roots if a.root is not None else []):
            d=f'{page}.d{root}';j=f'JoinReplay.R{root}';r=f'ProjectionRoot.R{root}'
            lines += [f'theorem complete{root} : Complete {d} := by','  constructor',
                '  · intro y',f'    change y∈{j}.profiles ∨ Forbidden (graph (extensions false (codes ({root} : Id)) 0 y.val 0))',
                f'    rw [{j}.parent_code]',f'    exact {r}.singles y',
                '  · intro x y c hx hy',
                f'    change ⟨y,c⟩∈{j}.adjacency x ∨ Forbidden (graph (extensions true (codes ({root} : Id)) x.val y.val c))',
                f'    rw [{j}.parent_code]',f'    exact {r}.pairs x y c hx hy']
        if a.root is not None:
            r=a.root;d=f'{page}.d{r}'
            lines.extend([f'theorem classify_root (t : Triple) : Classified (ambient (codes ({r} : Id)) t) :=',
                          f'  ProjectionFinish.classify (codes {d}.root) {d}.profiles {d}.adjacency {d}.words',
                          f'    complete{r}.singles complete{r}.pairs {page}.ok{r} t'])
            write(out,f'ProjectionComplete{r}',f'Erdos132.Coverage.ProjectionComplete.R{r}',
                  ['ProjectionUniversal',f'JoinPage{n}'],lines,'classify_root',[f'ProjectionR{r}'])
            print(f'root {r} aligns with exact terminal-join page {n}')
            return
        lines += [f'theorem all_rows : On Complete {page}.data :=', '  '+chain([f'ProjectionComplete.R{r}.complete{r}' for r in roots])]
        write(out,f'ProjectionJoinedPage{n}',f'Erdos132.Coverage.ProjectionJoinedPages.P{n}',
              ['ProjectionUniversal',f'JoinPage{n}'],lines,'all_rows',[f'ProjectionComplete{r}' for r in roots])
    for s,pages_ in enumerate(buckets):
        ns=f'Erdos132.Coverage.ProjectionJoinedShards.S{s}'
        lines=[f'theorem all_rows : On Complete JoinShards.S{s}.pages.flatten :=',
               '  on_flatten ('+chain([f'ProjectionJoinedPages.P{n}.all_rows' for n in sorted(pages_)])+')']
        write(out,f'ProjectionJoinedShard{s}',ns,['ProjectionUniversal',f'JoinShard{s}'],lines,'all_rows',[f'ProjectionJoinedPage{n}' for n in sorted(pages_)])
    lines=['private theorem complete : On Complete JoinAll.groups.flatten :=',
           '  on_flatten ('+chain([f'ProjectionJoinedShards.S{s}.all_rows' for s in range(a.shards)])+')',
           'theorem exhaustive (i : Id) (hi : sites i=6) (he : excluded i=false) (t : Triple) :',
           '    Classified (ambient (codes i) t) := by',
           '  apply classify_all JoinAll.groups.flatten JoinAll.checked ?_ complete i hi he t',
           '  intro j n ex','  exact JoinAll.covers j (by simp [qualifies,n,ex])']
    write(out,'ProjectionExhaustive','Erdos132.Coverage.ProjectionExhaustive',
          ['ProjectionUniversal'],lines,'exhaustive',['JoinAll']+[f'ProjectionJoinedShard{s}' for s in range(a.shards)])
    print(len(pages),'join pages and',sum(len(p) for p,_ in pages),'root connections')


if __name__=='__main__':main()
