import json,sys
from fractions import Fraction as F
c=json.loads(sys.argv[1]);N=c["neighbor_masks"]
assert N==[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
assert sum(n.bit_count() for n in N)==82
rows=[]
for i,r in enumerate(c["maximal"]):
    labels=r["bad_vertex_assignment"]
    same=[[u,v,labels[u]] for u in range(16) for v in range(u+1,16) if N[u]>>v&1 and labels[u]==labels[v]]
    rows.append(dict(index=i,support=r["support"],proper=not same,same_label_edges=same))
proper=[r for r in rows if r["proper"]]
assert len(rows)==103 and len(proper)==20
assert F(53,5)+30*F(3,100)==F(23,2)
assert F(3,100)/(F(1,5)-F(3,100))==F(3,17)
slack=-F(7,115)+F(39,115)*F(3,17)
assert slack==F(-2,1955)
print(json.dumps(dict(catalog_blob="00a970659d1aeab3d454754a62e6eb0f9d8c31bd",neighbor_masks=N,undirected_edges=41,catalog_count=103,proper_count=len(proper),nonproper_count=103-len(proper),proper_supports=[r["support"] for r in proper],proper_indices=[r["index"] for r in proper],histogram={str(n):sum(len(r["same_label_edges"])==n for r in rows) for n in sorted({len(r["same_label_edges"]) for r in rows})},proposed_three_percent={"fraction_lower":"7/23","fraction_upper":"16/23","legal_lower":"7/115","off_diagonal_illegal_upper":"39/115","charge_ratio":"3/17","net_defect_coefficient":str(slack),"kernel_status":"NOT_CLAIMED"},rows=rows),indent=2))
