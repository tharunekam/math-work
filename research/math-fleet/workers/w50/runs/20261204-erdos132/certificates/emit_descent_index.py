"""Assemble the checked root masks into a universal six-to-nine classification without large root lists."""
import argparse
import json
from pathlib import Path
from emit_projection_cells import conjunction


def combine(terms):
    if not terms: raise ValueError('cannot certify an empty block')
    if len(terms)==1:return terms[0]
    half=len(terms)//2
    return '(ProjectionDescentIndex.union '+combine(terms[:half])+' '+combine(terms[half:])+')'


def module(out, name, imports, namespace, lines, audits):
    text=['module','public import ProjectionDescentIndex']+['import '+n for n in imports]+[
        'public section',f'namespace {namespace}','open Erdos132.Coverage Erdos132.Coverage.Catalogue',
        'open Erdos132.Coverage.ProjectionDescentIndex Erdos132.Coverage.JoinCatalogue',
        'set_option exponentiation.threshold 6000','set_option maxRecDepth 32768','set_option maxHeartbeats 0']
    text+=lines+[f'end {namespace}']+[f'#print axioms {namespace}.{d}' for d in audits]
    (out/(name+'.lean')).write_text('\n'.join(text)+'\n')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path);a=p.parse_args();out=a.output;out.mkdir(parents=True,exist_ok=True)
    src=Path(__file__).resolve().parent
    removed=set(json.loads((src/'relaxed-nine-selected.json').read_text())['chosen_ids'])
    roots=[int(r) for r,tag,n,word in (l.split() for l in (src/'models.tsv').read_text().splitlines())
           if n=='6' and int(r) not in removed]
    if len(roots)!=4925 or len(set(roots))!=4925:raise ValueError('wrong six-site support')
    level=[];order=[]
    for page,start in enumerate(range(0,len(roots),24)):
        ids=roots[start:start+24];mask=sum(1<<r for r in ids)
        ns=f'Erdos132.Coverage.DescentIndexPages.P{page}';name=f'DescentIndexPage{page}'
        terms=[f'(singleton ({r} : Id) DescentComplete.R{r}.step)' for r in ids]
        module(out,name,[f'DescentComplete{r}' for r in ids],ns,
               [f'theorem covered : InMask {mask} := '+combine(terms)],['covered'])
        level.append((name,ns,mask));order.append(name)
    top=[]
    for shard,start in enumerate(range(0,len(level),16)):
        pages=level[start:start+16];mask=sum(m for _,_,m in pages)
        name=f'DescentIndexShard{shard}';ns=f'Erdos132.Coverage.DescentIndexShards.S{shard}'
        module(out,name,[m for m,_,_ in pages],ns,[f'theorem covered : InMask {mask} := '+
                    combine([f'{ns0}.covered' for _,ns0,_ in pages])],['covered'])
        order.append(name);top.append((name,ns,mask))
    mask=sum(m for _,_,m in top)
    lines=[f'@[expose] def bits : Nat := {mask}','theorem covered : InMask bits := '+
           combine([ns+'.covered' for _,ns,_ in top])]
    # The 87 blocks certify equality of the mask with the full eligibility predicate.
    for i in range(87):lines.append(f'theorem block{i} : rootBlock bits {i} = true := by decide')
    lines += ['theorem blocks : (List.range 87).all (rootBlock bits) = true := '+
              conjunction([f'block{i}' for i in range(87)]),
              'theorem exhaustive (i : Id) (six : sites i=6) (allowed : ReducedExcluded.excluded i=false)',
              '    (t : TriangleJoin.Triple) : ProjectionFinish.Classified (ProjectionFinish.ambient (codes i) t) :=',
              '  of_mask bits covered blocks i six allowed t']
    name='DescentExhaustive';module(out,name,[m for m,_,_ in top],'Erdos132.Coverage.DescentExhaustive',lines,['exhaustive'])
    (out/'descent-index.order').write_text('\n'.join(order+[name])+'\n')
    print(len(roots),'distinct eligible roots;',len(level),'pages;',len(top),'aggregate modules')


if __name__=='__main__':main()
