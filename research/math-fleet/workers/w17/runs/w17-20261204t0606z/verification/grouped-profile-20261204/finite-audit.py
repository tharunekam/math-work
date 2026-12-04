from fractions import Fraction as F
import json,hashlib
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
masks=[1,32,192,512,2048,8192,16384]
dummy=65535^sum(masks);masks.append(dummy)
labels=[next(k for k,m in enumerate(masks) if m>>v&1) for v in range(16)]
costs=[7,52,117,82,74,124,44,0]
edges={(0,1),(1,0),(0,4),(4,0),(1,3),(3,1),(2,5),(5,2)}
E=lambda i,j:i==7 or j==7 or (i,j)in edges
assert len(set(v for m in masks for v in range(16) if m>>v&1))==16
assert sum(m.bit_count() for m in masks)==16
assert all(not((masks[i]&masks[j])) for i in range(8) for j in range(8) if i!=j)
assert all(not(N[u]>>v&1)or E(labels[u],labels[v])for u in range(16)for v in range(16))
q=sum(costs[i]*costs[j] for i in range(8)for j in range(8)if E(i,j))
assert sum(costs)==500 and q==39308 and 25*q<=1000**2
support=sum(masks[:7])
assert N[6]&support==N[7]&support==8192
r={'schema_version':1,'source_appendix_blob':'89f3791d42a7c354feb9d756f5b16537db7e1df9','neighbor_masks':N,'class_masks':masks,'labels_for_vertices_0_through_15':labels,'numerator_caps':costs,'denominator':1000,'capacity_numerator_sum':sum(costs),'non_dummy_directed_quotient_edges':sorted(edges),'all_pairs_incident_dummy_included':True,'every_actual_directed_edge_covered':True,'quotient_ordered_energy_numerator':q,'energy_denominator':1000000,'energy_le_one_over_25':True,'dummy_numerator_zero':True,'false_twins':{'vertices':[6,7],'neighbor_intersection_with_selected_support':8192},'lean_kernel_verified':False,'scope':'Independent exact finite-data and arithmetic audit; combined Lean file is under parent-owned checking.'}
print(json.dumps(r,indent=2))
