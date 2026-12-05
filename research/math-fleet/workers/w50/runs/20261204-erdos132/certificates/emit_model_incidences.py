"""Emit an exact two-way incidence classification for the 111 retained six-site patterns."""
import argparse,hashlib,json,re
from pathlib import Path

def write(folder,name,body,digests):
    path=folder/(name+'.lean')
    path.write_text('\n'.join(body)+'\n')
    digests[path.name]=hashlib.sha256(path.read_bytes()).hexdigest()

def joined(exprs):
    if len(exprs)==1:return exprs[0]
    mid=len(exprs)//2
    return '(join '+joined(exprs[:mid])+' '+joined(exprs[mid:])+')'

def emit(data,positive,out):
    out.mkdir(exist_ok=True,parents=True)
    known=json.loads(positive.read_bytes())
    plan=json.loads(data.read_bytes())
    if plan['catalogue_sha256']!=known['catalogue_sha256'] or len(plan['selected'])!=51:raise ValueError('wrong input catalogue')
    good={(r,t):w for r,t,w in known['induced_witnesses']}
    if len(good)!=71:raise ValueError('wrong positive witness set')
    negative={};hashes={};negative_order=[]
    for idx,part in enumerate(plan['selected']):
        small=int(part['small_code']);num=part['sites'];target=part['target'];mod=f'InducedModelNegative{idx}'
        if not 3<=num<=6 or int(part['pattern'][::-1],4)!=small:raise ValueError('wrong small pattern')
        st=[ 'module','public import InducedSearch','public import CoverageCatalogue','public section',
             'namespace Erdos132.Coverage.'+mod,'open Catalogue InducedSearch','set_option maxRecDepth 262144',
             'set_option maxHeartbeats 0',
             f'theorem excluded : possible {num} 9 {small} (codes ({target} : Id)) = false := by decide']
        names=[]
        for root,target2,word in part['cases']:
            if target2!=target or (root,target) in negative or (root,target) in good:
                raise ValueError('duplicate or inconsistent incidence decision')
            seed=f'seed{root}';stop=f'no{root}';word=int(word)
            st.extend([f'theorem {seed} : Valid {num} 6 (by decide) {small} (codes ({root} : Id)) {word} := by decide',
                f'theorem {stop} (w : Nat) : ¬ Valid 6 9 (by decide) (codes ({root} : Id)) (codes ({target} : Id)) w := by',
                '  intro h',f'  have conflict := possible_of_chain {seed} h','  rw [excluded] at conflict','  cases conflict'])
            negative[root,target]=(mod,stop);names.append(stop)
        ns='Erdos132.Coverage.'+mod
        st+=['end '+ns,'#print axioms '+ns+'.excluded']+['#print axioms '+ns+'.'+name for name in names]
        write(out,mod,st,hashes);negative_order.append(mod)
    if set(good)|set(negative)!={(r,t) for r in range(5359,5470) for t in range(5521,5525)} or len(negative)!=373:
        raise ValueError('incomplete rooted incidence table')
    sections=[]
    for lo in range(5359,5470,16):
        hi=min(lo+15,5469);tag=f'InducedModelRows{lo}';sections.append(tag)
        needed={negative[r,t][0] for r in range(lo,hi+1) for t in range(5521,5525) if (r,t) in negative}
        st=['module','public import InducedModelInterface','public import TargetIncidences']+['public import '+q for q in sorted(needed)]
        ns='Erdos132.Coverage.'+tag
        st+=['public section','namespace '+ns,'open Catalogue InducedModelInterface','set_option maxRecDepth 16384','set_option maxHeartbeats 0']
        for r in range(lo,hi+1):
            st.extend([f'theorem row{r} : Row ({r} : Id) := by','  intro t target','  rcases target with rfl | rfl | rfl | rfl'])
            for t in range(5521,5525):
                if (r,t) in good:
                    st.append(f'  · exact present (by decide) TargetCatalogue.edge{r}_{t}')
                else:
                    m,proof=negative[r,t];st.append(f'  · exact absent (by decide) {m}.{proof}')
        st+=[f'theorem covered : Interval {lo} {hi} := '+joined([f'(single ({r} : Id) row{r})' for r in range(lo,hi+1)]),
             'end '+ns,'#print axioms '+ns+'.covered']
        write(out,tag,st,hashes)
    top='InducedModelIncidences'
    ns='Erdos132.Coverage.'+top
    st=['module']+['public import '+q for q in sections]+['public section','namespace '+ns,
        'open InducedModelInterface','set_option maxRecDepth 16384','set_option maxHeartbeats 0',
        'theorem exact_incidence : Interval 5359 5469 := '+joined([q+'.covered' for q in sections]),
        'end '+ns,'#print axioms '+ns+'.exact_incidence']
    write(out,top,st,hashes)
    record={'negative_proofs':negative_order,'interval_proofs':sections,'final':top,'sha256':hashes}
    (out/'source-manifest.json').write_text(json.dumps(record,indent=2)+'\n')
    return record

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data',type=Path);parser.add_argument('positive',type=Path);parser.add_argument('output',type=Path)
    a=parser.parse_args()
    record=emit(a.data,a.positive,a.output)
    print(len(record['sha256']),'Lean modules emitted for 373 excluded and 71 explicit positive pairs')
