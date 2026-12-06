"""Certify a small marked graph atlas using explicit isomorphisms for all one-edge extensions."""
from itertools import combinations
import argparse,hashlib,json
from pathlib import Path

def degree_table(n,edges):
    neighbours=[set() for _ in range(n)]
    for a,b in edges:neighbours[a].add(b);neighbours[b].add(a)
    return neighbours

def signature(adj):
    return tuple(sorted((len(x),tuple(sorted(len(adj[j]) for j in x))) for x in adj))

def match(left,right):
    n=len(left);domains=[]
    for i in range(n):
        sig=lambda A,i:(len(A[i]),sorted(len(A[j]) for j in A[i]))
        domains.append([j for j in range(n) if sig(left,i)==sig(right,j)])
    order=sorted(range(n),key=lambda i:(len(domains[i]),-len(left[i]),i));p={}
    def solve(t,used):
        if t==n:return tuple(p[i] for i in range(n))
        i=order[t]
        for v in domains[i]:
            if v in used or any((j in left[i]) != (u in right[v]) for j,u in p.items()):continue
            p[i]=v
            result=solve(t+1,used|{v})
            if result:return result
            del p[i]
        return None
    return solve(0,set())

def word(n,edges):
    return sum(1<<(n*a+b) for a,b in edges)

def emit(atlas,output,n,maximum):
    output.mkdir(parents=True,exist_ok=True)
    levels=[[] for _ in range(maximum+1)];levels[0]=[()]
    for line in atlas.read_text().splitlines():
        k,*coded=map(int,line.split())
        if k>maximum:continue
        fine=tuple(tuple(divmod(z,10)) for z in coded)
        assert len(fine)==k and all(0<=a<b<n for a,b in fine)
        levels[k].append(fine)
    assert [len(q) for q in levels]==([1,1,2,5] if (n,maximum)==(9,3) else [1,1,2,5,11,26,66])
    words=[[word(n,row) for row in level] for level in levels]
    common='SparseShapeNumbers'+str(n)
    name='Erdos132.SparseMarkedAtlas.N'+str(n)
    header=['module','public import SparseMarkedCheck','public section','namespace '+name]
    nums=header+['@[expose] def level : Nat → List Nat']
    for k,ws in enumerate(words):nums.append(f'  | {k} => ['+', '.join(map(str,ws))+']')
    nums+=['  | _ => []','end '+name,''];(output/(common+'.lean')).write_text('\n'.join(nums))
    evidence=[]
    refs=[]
    edgeChoices=list(combinations(range(n),2))
    for k in range(maximum):
        candidate={}
        for wi,e in enumerate(levels[k+1]):
            adj=degree_table(n,e);candidate.setdefault(signature(adj),[]).append((wi,adj))
        for wi,e in enumerate(levels[k]):
            parent=word(n,e);byedge={}
            for a,b in edgeChoices:
                if (a,b) in e:continue
                new=tuple(sorted(e+((a,b),)));adj=degree_table(n,new)
                answer=None
                for wj,adj2 in candidate.get(signature(adj),[]):
                    p=match(adj,adj2)
                    if p:
                        assert sorted(p)==list(range(n))
                        assert {(min(p[i],p[j]),max(p[i],p[j])) for i,j in new}==set(levels[k+1][wj])
                        answer=(words[k+1][wj],sum(v*16**i for i,v in enumerate(p)))
                        break
                assert answer is not None, (k,wi,a,b)
                byedge[n*a+b]=answer
            module=f'SparseShape{n}K{k}P{wi}';ref=f'parent{k}_{wi}'
            head=['module','public import '+common,'public section','namespace '+name,
                  'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
                  '@[expose] def picks'+ref+' : Nat → Nat×Nat']
            # Edges whose images agree share a pattern match clause for that witness.
            for edge,(dst,perm) in byedge.items():head.append(f'  | {edge} => ({dst},{perm})')
            head+=['  | _ => (0,0)',f'theorem {ref} : Checked (n:={n}) (level {k+1}) {parent} picks{ref} := by decide +kernel',
                   'end '+name,'#print axioms '+name+'.'+ref,'']
            (output/(module+'.lean')).write_text('\n'.join(head));refs.append((k,wi,module,ref))
            evidence.append({'level':k,'word':parent,'extension_count':len(byedge),'emit':module})
    full=['module']+['public import '+m for _,_,m,_ in refs]+['public section','namespace '+name,
        'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
        f'theorem closed : Closed (n:={n}) {maximum} level := by','  intro k bound',
        '  have casesK : '+' ∨ '.join(f'k={i}' for i in range(maximum))+' := by omega',
        '  rcases casesK with '+' | '.join('rfl' for _ in range(maximum))]
    for k in range(maximum):
        full+=['  · intro w member a b ne free','    simp only [level,List.mem_cons,List.not_mem_nil,or_false] at member']
        ids=[(m,ref) for rk,wi,m,ref in refs if rk==k]
        if len(ids)==1:full+=['    subst w',f'    exact from_checked {ids[0][1]} a b ne free']
        else:
            full+=['    rcases member with '+' | '.join('rfl' for _ in ids)]
            full += [f'    · exact from_checked {ref} a b ne free' for _,ref in ids]
    full += [f'theorem classification {{k : Nat}} {{G : Graph {n}}} (built : History k G) (bound : k≤{maximum}) :',
        '    ∃ w∈level k, Relabel G (unpack w) := cover (by decide) closed built bound',
        'end '+name,'#print axioms '+name+'.classification','']
    aggregate=f'SparseAllShapes{n}';(output/(aggregate+'.lean')).write_text('\n'.join(full))
    manifest={'n':n,'max_edges':maximum,'counts':[len(z) for z in levels],
              'one_edge_extensions':sum(r['extension_count'] for r in evidence),'parents':evidence,
              'check_order':[common]+[m for _,_,m,_ in refs]+[aggregate]}
    manifest['source_hashes']={x:hashlib.sha256((output/(x+'.lean')).read_bytes()).hexdigest() for x in manifest['check_order']}
    (output/f'atlas{n}.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(n,manifest['counts'],manifest['one_edge_extensions'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('atlas',type=Path);p.add_argument('out',type=Path)
    p.add_argument('n',type=int,choices=[9,10]);a=p.parse_args()
    emit(a.atlas,a.out,a.n,3 if a.n==9 else 6)
