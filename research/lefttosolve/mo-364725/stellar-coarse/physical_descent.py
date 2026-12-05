"""Find and validate a physical failure of one-row descent at a stellar split."""
import argparse
import base64
import hashlib
from collections import Counter, defaultdict, deque
from itertools import combinations
import json
import random


def subfaces(t):
    return [(t[:i]+t[i+1:],(-1)**i) for i in range(len(t))]


def prepare(tetrahedra):
    incidence=defaultdict(dict)
    for i,t in enumerate(tetrahedra):
        assert tuple(sorted(t))==t and len(set(t))==4
        for face,coefficient in subfaces(t): incidence[face][i]=coefficient
    dual=[[] for t in tetrahedra]
    for face,marks in incidence.items():
        if len(marks)!=2: continue
        (x,a),(y,b)=marks.items()
        dual[x].append((y,-a*b,face))
        dual[y].append((x,-a*b,face))
    return incidence,dual


def cycle_through(dual,v,first,last,blocked):
    """Shortest negative lifted return walk, accepted only if its projection is simple."""
    a,sgna,path_a=first
    b,sgnb,path_b=last
    target=(b,-sgna*sgnb)
    start=(a,1)
    queue=deque([start]); parent={start:None}
    while queue and target not in parent:
        u,s=queue.popleft()
        for w,f,r in dual[u]:
            state=(w,s*f)
            if w==v or w in blocked or state in parent: continue
            parent[state]=((u,s),r)
            queue.append(state)
    if target not in parent: return None
    vertices=[v]; edges=[path_a]
    path=[]; state=target
    while state!=start:
        prev,r=parent[state]; path.append((state[0],r)); state=prev
    vertices.append(a)
    for u,r in reversed(path):
        vertices.append(u);edges.append(r)
    edges.append(path_b)
    if len(set(vertices))!=len(vertices): return None
    return vertices,edges


def find_structure(tetrahedra,inc,dual):
    rng=random.Random(98371)
    branches=[(r,m) for r,m in inc.items() if len(m)==3]
    for attempt in range(20):
        rng.shuffle(branches)
        for edges in dual: rng.shuffle(edges)
        for exceptional,marks in branches:
            for junction,mark in marks.items():
                other=set(marks)-{junction}
                if len(dual[junction])!=3: continue
                for j,k in combinations(range(3),2):
                    left,right=dual[junction][j],dual[junction][k]
                    branch,first_sign,branch_face=dual[junction][3-j-k]
                    if left[0] in other or right[0] in other: continue
                    res=cycle_through(dual,junction,left,right,other|{branch})
                    if res is None: continue
                    cycle,cycle_edges=res
                    seen=set(cycle)
                    # Keep the junction branch entirely outside the chosen cycle.
                    parent={branch:(junction,branch_face)}
                    sign={branch:first_sign}; queue=deque([branch])
                    while queue and not other <= parent.keys():
                        u=queue.popleft()
                        for w,sgn,r in dual[u]:
                            if w in parent or w in seen: continue
                            sign[w]=sign[u]*sgn;parent[w]=(u,r);queue.append(w)
                    if not other<=parent.keys(): continue
                    if any(sign[w]*marks[w]!=mark for w in other): continue
                    tree_edges=set()
                    for w in other:
                        while w!=junction:
                            w,r=parent[w];tree_edges.add(r)
                    # All unused tetrahedra attach as trees, leaving zero flow on their edges.
                    kept=set(cycle_edges)|tree_edges
                    covered={u for r in kept for u in inc[r]}; todo=deque(sorted(covered))
                    while todo:
                        u=todo.popleft()
                        for w,sgn,r in dual[u]:
                            if w in covered: continue
                            covered.add(w);todo.append(w);kept.add(r)
                    if len(covered)!=len(tetrahedra): continue
                    return junction,exceptional,sorted(kept)
    raise RuntimeError("no sign-coherent physical branch found")


def audit(tetrahedra,inc,junction,exceptional,ordinary):
    n=len(tetrahedra)
    assert len(ordinary)==len(set(ordinary))==n and exceptional not in ordinary
    graph={u:{} for u in range(n)}
    for edge in ordinary:
        assert len(inc[edge])==2
        (u,a),(v,b)=inc[edge].items()
        graph[u][v]=edge;graph[v][u]=edge
    # Solve the literal left null equation. The exceptional minor is 2 because the
    # remaining connected, unicyclic signed graph has one negative cycle.
    coeff={exceptional:2}
    required=[-2*inc[exceptional].get(u,0) for u in range(n)]
    leaves=deque(u for u in graph if len(graph[u])==1)
    while leaves:
        u=leaves.popleft()
        if len(graph[u])!=1:continue
        v,edge=graph[u].popitem();del graph[v][u]
        coeff[edge]=required[u]*inc[edge][u]
        required[v]-=coeff[edge]*inc[edge][v]
        if len(graph[v])==1: leaves.append(v)
    active=[u for u in graph if graph[u]]
    assert len(active)>=3 and all(len(graph[u])==2 for u in active)
    u=active[0]; prev=None; users=[]; edges=[]
    while u not in users:
        users.append(u); w,edge=next((v,e) for v,e in graph[u].items() if v!=prev)
        edges.append(edge);prev,u=u,w
    assert u==users[0] and len(users)==len(active)
    # The sign after transporting across the whole cycle fixes its determinant.
    cycle_sign=1
    for edge in edges:
        (i,a),(j,b)=inc[edge].items();cycle_sign *= -a*b
    assert cycle_sign==-1
    solutions=[]
    for x in (-3,3):
        val=x; assignments={}
        for i,(vertex,r) in enumerate(zip(users,edges)):
            previous=edges[i-1]
            val=(required[vertex]-inc[previous][vertex]*val)*inc[r][vertex]
            assignments[r]=val
        if val==x: solutions.append(assignments)
    assert len(solutions)==1;coeff.update(solutions[0])
    assert len(coeff)==n+1
    residual=[0]*n
    for r,c in coeff.items():
        for j,a in inc[r].items(): residual[j]+=a*c
    assert not any(residual)
    assert not any(abs(x)==1 for x in coeff.values())
    facets=[r for r,a in subfaces(tetrahedra[junction])]
    assert set(facets)<=coeff.keys()
    pair=next((p for p in combinations(facets,2)
               if abs(sum(coeff[r]*inc[r][junction] for r in p))==1),None)
    assert pair is not None
    return {"top_dimension":3,"top_count":n,"subdivided_tetrahedron":tetrahedra[junction],
            "exceptional_row":exceptional,"selected_old_row_count":len(coeff),
            "cycle_length":len(edges),"negative_cycle_sign":cycle_sign,
            "cofactor_absolute_histogram":dict(sorted(Counter(map(abs,coeff.values())).items())),
            "four_signed_terms":[[r,coeff[r]*inc[r][junction]] for r in facets],
            "split_first_group":pair,
            "refined_minor_absolute_value":abs(sum(coeff[r]*inc[r][junction] for r in pair)),
            "ordinary_selected":ordinary}


def ordinary_tree(tetrahedra,inc,rows):
    graph=[[] for t in tetrahedra]
    for r in rows:
        (u,a),(v,b)=inc[r].items()
        graph[u].append((v,-a*b));graph[v].append((u,-a*b))
    if len(rows)!=len(tetrahedra)-1: return None
    color={0:1};todo=deque([0])
    while todo:
        u=todo.popleft()
        for v,sgn in graph[u]:
            value=color[u]*sgn
            if v in color:
                if color[v]!=value:return None
            else:color[v]=value;todo.append(v)
    return color if len(color)==len(tetrahedra) else None


def physical_refinement(tets,inc,record,ordinary):
    target=tuple(record["subdivided_tetrahedron"])
    old_faces=[r for r,a in subfaces(target)]
    first={tuple(r) for r in record["split_first_group"]}
    # The cap disk barycenter is one past the last vertex of an old tetrahedron.
    new_vertex=2+max(max(t) for t in tets)
    new_tets=[t for t in tets if t!=target]+[(*r,new_vertex) for r in old_faces]
    newrows,_=prepare(new_tets)
    groups=(first,set(old_faces)-first)
    internal=[]
    for group in groups:
        r,s=group
        internal.append(tuple(sorted((*set(r).intersection(s),new_vertex))))
    colors=ordinary_tree(new_tets,newrows,ordinary+internal)
    assert colors is not None
    exceptional=tuple(record["exceptional_row"])
    product=sum(x*colors[v] for v,x in newrows[exceptional].items())
    assert abs(product)==1
    # In this example one outside old triangle suffices to recover another old unit.
    candidates=[r for r,m in inc.items() if len(m)==3 and r!=exceptional]
    # The selected high-degree junction visibly belongs to the old negative cycle.
    for r,a in subfaces(target):
        if r==exceptional:continue
        colors=ordinary_tree(tets,inc,[f for f in ordinary if f!=r])
        if colors is None:continue
        extra=next((f for f in candidates if abs(sum(x*colors[v] for v,x in inc[f].items()))==1),None)
        if extra:
            return {"new_vertex":new_vertex,"internal_selected_ridges":sorted(internal),
                    "order":len(new_tets),"verified_tree_edges":len(ordinary)+2,
                    "literal_refined_branch_sum":product,"old_unit_external_row":extra,
                    "old_unit_removed_rows":[r,exceptional]}
    raise RuntimeError("Could not recover the alternative old unit by exchange")


def pack(universe,ordinary):
    bits=bytearray((len(universe)+7)//8)
    selected=set(ordinary)
    for i,r in enumerate(universe):
        if r in selected:bits[i//8]|=1<<(i%8)
    return base64.b64encode(bits).decode()


def unpack(universe,encoding):
    bits=base64.b64decode(encoding,validate=True)
    assert len(bits)==(len(universe)+7)//8
    return [r for i,r in enumerate(universe) if bits[i//8]>>(i%8)&1]


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("tetrahedra"); parser.add_argument("certificate")
    parser.add_argument("--replay",action="store_true")
    args=parser.parse_args()
    tets=[tuple(t) for t in json.load(open(args.tetrahedra))]
    inc,dual=prepare(tets)
    if args.replay:
        old=json.load(open(args.certificate))
        j=tets.index(tuple(old["subdivided_tetrahedron"]))
        ords=unpack(sorted(inc),old["ordinary_row_bitmap_base64"])
        record=audit(tets,inc,j,tuple(old["exceptional_row"]),ords)
    else:
        j,e,ords=find_structure(tets,inc,dual)
        record=audit(tets,inc,j,e,ords)
    ords=record.pop("ordinary_selected")
    record["verified_physical_stellar_matrix"]=physical_refinement(tets,inc,record,ords)
    record["ordinary_row_bitmap_base64"]=pack(sorted(inc),ords)
    record["tetrahedron_sha256"]=hashlib.sha256(json.dumps(tets,separators=(",",":")).encode()).hexdigest()
    if args.replay:
        assert json.loads(json.dumps(record))==old
    else:
        with open(args.certificate,"w") as out:json.dump(record,out,sort_keys=True,separators=(",",":"))
    del record["ordinary_row_bitmap_base64"]
    print(json.dumps(record,sort_keys=True))


if __name__=="__main__":main()
