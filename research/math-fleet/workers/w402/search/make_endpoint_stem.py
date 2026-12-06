"""Extract a complete growth subtree and its individual path witnesses from an original packed certificate."""
from pathlib import Path
from collections import defaultdict
import sys,json,zlib,hashlib
here=Path(__file__).resolve().parent
worker=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(worker/'search'))
from check_growth_physical import inputs, members, add_edge, neighbors_of, forbidden_endpoints
from pack_growth_bank import read_bank, rows_of_addresses
from geodesic_surplus import packed_rows

source,plan=inputs(worker,6)
_,nodes,_=read_bank(source)
roots=rows_of_addresses(source,plan)
archive=json.loads(zlib.decompress((here/'witness-six.json.zlib').read_bytes()))
paths=archive['witnesses']
def mask(path):
    return sum(1 << (22*min(u,v)+max(u,v)) for u,v in zip(path,path[1:]))
masks=[mask(xs) for xs in paths]
by_pair=defaultdict(list)
for i,xs in enumerate(paths):by_pair[xs[0],xs[-1]].append(i)
def board(rows,n):
    return sum(rows[x] << (22*x) for x in range(n))

def walk(n,rows,pc,trace):
    if len(trace)>=36:raise OverflowError
    node=nodes[pc];x=node.fields%32;t=node.tag
    degree=[row.bit_count() for row in rows[:n]]
    saturated=sum(1<<v for v in range(n) if v<2 and degree[v]>=2 or degree[v]>=3 and rows[v]&3)
    candidates=((1<<n)-1)&~(rows[x]|(1<<x)|saturated)
    blocked,_=forbidden_endpoints(rows,x,candidates,n)
    bits=board(rows,n)
    ids=[]
    for y in members(candidates&blocked):
        ids.append(next(i for i in by_pair[min(x,y),max(x,y)] if masks[i]&bits==masks[i]))
    trace.append((pc,t,x,ids))
    def extend(v,child):walk(max(n,v+1),add_edge(rows,x,v),child,trace)
    if t==2:return
    if t==3:extend(node.fields>>5,node.children[0]);return
    if t==4:extend(n,node.children[0]);return
    assert t in (5,6)
    children_by_name=dict(zip(members(node.fields>>5),node.children,strict=True))
    for v in members(candidates&~blocked):extend(v,children_by_name[v])
    if t==6 and n<21:extend(n,children_by_name[n])

def emit(target,graph,n,rows,pc,trace):
    addresses=sorted({entry[0] for entry in trace})
    chosen=sorted({i for _,_,_,refs in trace for i in refs})
    translate={k:i for i,k in enumerate(chosen)}
    per_pivot=defaultdict(set)
    for _,_,x,ids in trace:per_pivot[x].update(translate[i] for i in ids)
    def lookup(label,domain,codomain,rows,default):
        return 'private def '+label+' : '+domain+' → '+codomain+'\n'+''.join('  | '+str(i)+' => '+v+'\n' for i,v in rows)+'  | _ => '+default+'\n'
    def opcode(address):
        node=nodes[address];x=node.fields%32;y=(node.fields>>5)%32
        if node.tag==2:return f'.shortage {x}'
        if node.tag==3:return f'.forced {x} {y} {node.children[0]}'
        if node.tag==4:return f'.fresh {x} {node.children[0]}'
        edges=list(zip(members(node.fields>>5),node.children,strict=True))
        child='(fun j => '+''.join(f'if j = {v} then {c} else ' for v,c in edges)+'0)'
        return ('.named' if node.tag==5 else '.branch')+f' {x} '+child
    s='import HintedProgram\nnamespace W402.EndpointSample.Stem\nopen W402.GrowthProgram W402.EndpointMasks\n'
    s+=lookup('entry','Nat','PathEntry',[(translate[i],f'⟨{paths[i][0]},{paths[i][-1]},{len(paths[i])-1},{hex(masks[i])}⟩') for i in chosen], '⟨0,0,0,0⟩')
    s+=lookup('tail','Nat','List Nat',[(translate[i],str(paths[i][1:])) for i in chosen],'[]')
    s+=lookup('targets','Nat','List Nat',[(x,str(sorted(ids))) for x,ids in sorted(per_pivot.items())],'[]')
    s+=lookup('program','Nat','Instruction',[(q,opcode(q)) for q in addresses],'.invalid')
    s+='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    s+=f'private def seed : Board := ⟨{n},{hex(board(rows,n))}⟩\n'
    s+=f'private def hints (_ : Board) (x : Nat) : List Nat := (targets x).filter (fun i => decide (i < {len(chosen)}))\n'
    s+=f'private theorem bankChecked : (List.range {len(chosen)}).all (fun i => (entry i).checked 22 (tail i)) = true := by decide +kernel\n'
    s+='theorem certified : check 21 false (hintedAllow false entry hints) program '+str(len(trace)+1)+f' seed {pc} = true := by decide +kernel\n'
    s+='theorem impossible {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (w : World G a b false) : ¬ Nonempty (Placement G.Adj a b seed) := by\n'
    s+='  apply checked_hinted_board_impossible w entry hints _ program _ _ _ certified\n  intro g x i member\n  exact ⟨tail i, List.all_eq_true.mp bankChecked i (List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp member).2))⟩\n'
    s+='end W402.EndpointSample.Stem\n#print axioms W402.EndpointSample.Stem.certified\n#print axioms W402.EndpointSample.Stem.impossible\n'
    target.write_text(s)
    info={'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'root':graph,'address':pc,'physical_visits':len(trace),'distinct_opcodes':len(addresses),'tags':sorted({t for _,t,_,_ in trace}),'paths':len(chosen),'packed_bytes':len(s.encode())}
    target.with_suffix('.json').write_text(json.dumps(info,indent=2)+'\n')
    print(json.dumps(info),flush=True)
for k,((n,edges,x,_,_),addresses) in enumerate(zip(packed_rows(source),roots,strict=True)):
    rows=neighbors_of(n,edges)
    for v,pc in enumerate(addresses):
        if not pc:continue
        order=max(n,v+1);new=add_edge(rows,x,v);trace=[]
        try:walk(order,new,pc,trace)
        except OverflowError:continue
        if not (4<=len(trace)<=8 and len({t for _,t,_,_ in trace})>=3):continue
        emit(Path(sys.argv[2]),[k,v],order,new,pc,trace)
        raise SystemExit
raise ValueError('no matching complete root')
