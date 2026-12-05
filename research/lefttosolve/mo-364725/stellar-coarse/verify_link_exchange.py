"""Show the within-group exchange identity can contain a genuine 3-2 cancellation."""
import json
import sys
from collections import deque
from itertools import combinations
from physical_descent import audit, ordinary_tree, physical_refinement, prepare, subfaces, unpack


def two_components(tetrahedra,incidence,edges):
    graph=[[] for t in tetrahedra]
    for edge in edges:
        (u,a),(v,b)=incidence[edge].items()
        graph[u].append((v,-a*b));graph[v].append((u,-a*b))
    label={};color={};number=0
    for start in range(len(tetrahedra)):
        if start in label:continue
        label[start]=number;color[start]=1;queue=deque([start])
        while queue:
            u=queue.popleft()
            for v,s in graph[u]:
                if v in label:
                    assert color[v]==color[u]*s
                else:
                    label[v]=number;color[v]=color[u]*s;queue.append(v)
        number+=1
    assert number==2 and len(edges)==len(tetrahedra)-2
    return label,color


def main():
    tetrahedra=[tuple(t) for t in json.load(open(sys.argv[1]))]
    witness=json.load(open(sys.argv[2]))
    incidence,_=prepare(tetrahedra)
    ordinary=unpack(sorted(incidence),witness["ordinary_row_bitmap_base64"])
    marked=tuple(witness["exceptional"])
    sigma=tuple(witness["tetrahedron"])
    cert=audit(tetrahedra,incidence,tetrahedra.index(sigma),marked,ordinary)
    cert["split_first_group"]=witness["split_group"]
    physical_refinement(tetrahedra,incidence,cert,ordinary)
    group={tuple(r) for r in witness["split_group"]}
    other={r for r,a in subfaces(sigma)}-group
    selected=set(ordinary)|{marked};computed=[]
    for part in [group,other]:
        edge=tuple(sorted(set.intersection(*(set(r) for r in part))))
        outside=[r for r in sorted(incidence) if set(edge)<=set(r) and r not in selected]
        retained=set(ordinary)-part
        if marked in part:
            values=ordinary_tree(tetrahedra,incidence,retained)
            assert values is not None
        else:
            label,colors=two_components(tetrahedra,incidence,retained)
            reduced=[sum(c*colors[i] for i,c in incidence[marked].items() if label[i]==j)
                     for j in (0,1)]
            assert sorted(map(abs,reduced))==[1,2]
            # The second row of the residual two-by-two determinant is the added triangle.
            values={i:(reduced[1] if label[i]==0 else -reduced[0])*colors[i] for i in label}
        determinants=[sum(w*values[v] for v,w in incidence[r].items()) for r in outside]
        contributions=[dict(subfaces(r))[edge]*d for r,d in zip(outside,determinants)]
        assert abs(sum(contributions))==1
        computed.append([edge,outside,determinants])
        print(edge,contributions)
    assert json.loads(json.dumps(computed))==witness["within_group_results"]


if __name__=="__main__":main()
