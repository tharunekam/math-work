from itertools import combinations
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import argparse,json,subprocess
from geometry import H,SITES

spec=spec_from_file_location('cyclotomic12_controls',Path(__file__).resolve().parents[1]/'harborth_triangles'/'controls.py');C=module_from_spec(spec);spec.loader.exec_module(C)

def geometry():
    for d,x,y in [(1,(0,0),(0,0)),(1,(1,0),(0,0)),(3,(-2,1),(4,-1)),(7,(2,3),(-3,1))]:
        t=C.add(C.lift(x),C.mul(C.I,C.lift(y)));P={q:C.add(C.scale(d,C.coordinate(H.A[q[0]])),C.mul(t,C.coordinate(H.B[q[1]]))) for q in SITES}
        W=(C.scale(d*d,C.one),C.scale(d,C.lift(x)),C.scale(d,C.lift(y)),C.mul(t,C.bar(t)))
        for p,q in combinations(SITES,2):
            a=C.sub(P[p],P[q]);assert C.mul(a,C.bar(a))==C.value(H.squared(p,q),W)
        for p,q,r in combinations(SITES,3):
            a=C.sub(P[p],P[r]);b=C.sub(P[q],P[r]);assert C.sub(C.mul(C.bar(a),b),C.mul(a,C.bar(b)))==C.mul(C.scale(2,C.I),C.value(H.area(p,q,r),W))
        print(json.dumps({'parameter':[d,x,y],'physical_sites':len(set(P.values())),'pairs':496,'triples':4960}))

def run_cyclic(binary,reps,small,color_mapping,name,target,forbid=False):
    pos={p:i for i,p in enumerate(small)};N=len(pos)
    outside={p:i for i,p in enumerate(sorted(set(reps)-set(small)))};assert len(outside)<=16
    def edge(i,j):
        p,q=reps[i],reps[j]
        if p==q:return 0
        if p in pos and q in pos:
            s=(pos[p]-pos[q])%N;return color_mapping[min(s,N-s)]
        if p in pos:return 16+pos[p]
        if q in pos:return 16+pos[q]
        return 48+(outside[p]+outside[q])%16
    assert all(len(set(reps[j::4]))==8 for j in range(4))
    rows=['102 1',*(f'{i} 0 0 0 0 0 0 0' for i in range(102)),f'{int(not forbid)} 0 0 0 0 0 0 0',
        ' '.join(str(edge(i,j)) for i,j in combinations(range(32),2)), ' '.join('0' for _ in combinations(range(32),3)), '1 1 0 0 0 0 0 0 0']
    pr=subprocess.run([binary],input='\n'.join(rows)+'\n',capture_output=True,text=True,check=True)
    hits=[row for row in pr.stdout.splitlines() if row.startswith('CANDIDATE')]
    if target is None:assert not hits,(name,hits)
    else:assert len(hits)==1 and int(hits[0].split()[3])==target,(name,hits)
    print(json.dumps({'control':name,'physical_sites':len(set(reps)),'subset_size':N,'expected_first_target':target,'solver':pr.stdout.splitlines()}))

def controls(binary):
    high=[0,65,65,66,67,68,69,70,71];model=list(range(32));small=list(range(1,17))
    run_cyclic(binary,model,small,high,'only_inner_anchor_in_target',16)
    model[16]=2;small=[2]+[a for a in range(3,18) if a!=16]+[18]
    assert len(small)==16 and 0 not in small and 2 in small
    run_cyclic(binary,model,small,high,'inner_anchor_uses_earlier_physical_representative',16)
    model=list(range(32));model[4]=1
    col={model[i] for i in range(0,32,4)};small=sorted(col)+[i for i in sorted(set(model)) if i not in col][:8]
    run_cyclic(binary,model,small,high,'incomplete_rule_rejects_duplicate_mapped_full_cluster_at16',None)
    model=list(range(26))+list(range(6));small=list(range(26));spectrum=[0,65,65,*range(66,77)]
    run_cyclic(binary,model,small,spectrum,'all_clusters_allowed_at26',26)
    run_cyclic(binary,model,small,spectrum,'all_triples_forbidden',None,True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('binary');a=p.parse_args();geometry();controls(a.binary)
