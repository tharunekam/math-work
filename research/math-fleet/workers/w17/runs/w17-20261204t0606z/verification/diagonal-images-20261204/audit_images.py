import json,math,hashlib
from fractions import Fraction as F
from pathlib import Path
p=Path(__file__).resolve().parent
d=json.loads((p/"images.json").read_text())
expected=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
assert d["neighbor_masks"]==expected
N=expected;n=16
assert sum(x.bit_count() for x in N)==82
seed=d["codes"][0];reports=[]
gap=[F(x) for x in ["1/380","9/95","5/76","7/380","9/95","5/76","6/95","9/95","29/760","79/760","67/760","67/760","41/760","63/760","0","17/380"]]
for k,c in enumerate(d["codes"]):
    labels=c["labels"];a=c["caps"];R=c["rows"];perm=c["permutation"]
    assert len(labels)==len(a)==len(R)==len(perm)==n
    assert sorted(perm)==list(range(n)) and all(perm[perm[i]]==i for i in range(n))
    assert all(((N[i]>>j)&1)==((N[perm[i]]>>perm[j])&1) for i in range(n) for j in range(n))
    assert all(labels[perm[i]]==seed["labels"][i] for i in range(n))
    assert a==seed["caps"] and R==seed["rows"]
    assert all(0<=x<n for x in labels) and all(x>=0 for x in a)
    assert all(not ((N[u]>>v)&1) or ((R[labels[u]]>>labels[v])&1) for u in range(n) for v in range(n))
    assert sum(a)==500
    score=sum((a[i]*a[j] if i==j else 2*a[i]*a[j]) for i in range(n) for j in range(n) if (R[i]>>j)&1)
    assert score==74633==c["diagonal_score"] and score<=80000
    groups=[sum(1<<v for v in range(n) if labels[v]==i) for i in range(n)]
    guards=[]
    for i,amount in enumerate(a):
        if not amount:continue
        g=math.gcd(amount,1000)
        coeff=[1000//g if labels[v]==i else 0 for v in range(n)]
        guards.append({"class":i,"mask":groups[i],"integer_constant":-amount//g,"integer_coefficients":coeff,"positive_scale":str(F(1000,g)),"guard":"mass(group)>=amount/1000","gap760_slack":str(sum(gap[v] for v in range(n) if labels[v]==i)-F(amount,1000))})
    reports.append({"index":k,"permutation":perm,"labels":labels,"active_groups":groups[:6],"guard_count":len(guards),"guards":guards,"sum":sum(a),"doubled_score":score,"ordered_energy_bound":str(F(score,2000000)),"margin_to_1_25":str(F(1,25)-F(score,2000000)),"gap760_covered":all(F(g["gap760_slack"])>=0 for g in guards)})
assert reports[0]["active_groups"]==[2,4,16,32,1032,40960]
out={"status":"EXACT_FINITE_CODE_AND_NORMALIZATION_AUDIT_PASS","input_blob":"575201c238e5b0ec8639af66e733f6de2f145b91","seed_blob":"dfe2cdd881aa8410d9d57b31453b6d5d21fdfbf1","generic_helper_blob":"a717b24ab451afe0ae185a9e7a2abedc0fcd3acb","generic_helper_run":47426183987,"mantel_code_interface_blob":"1601f72fe6ac65e36c8ba3d8decae673992e08d2","mantel_code_interface_run":47427968398,"records":reports,"scope":"Each of four globally sound conditional sufficient cells. Graph automorphisms transport the cell, not asymmetric search-domain assumptions. The finite image Lean appendix is prepared for a parent-owned kernel check; this exact integer audit is not itself a Lean invocation.","target_verified":False}
(p/"independent-audit.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out))
