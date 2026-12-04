"""Build a small, kernel-validated cache for common query intervals."""
from pathlib import Path
from collections import Counter,defaultdict
import hashlib, json,sys
from generate_linear_plan import LinearTree,ROOTS
from audit_linear_caps import price,prime_floor
HERE=Path(__file__).resolve().parent; W=HERE.parent.parent
n=int(sys.argv[1]) if len(sys.argv)>1 else 100
hits=Counter(); lows={}
for label in ROOTS:
    tree=LinearTree(label)
    for i,(tokens,v,N) in tree.states.items():
        if tree.code[i]!=0:continue
        for q in tokens:
            r=prime_floor(q,N);key=(q,r);hits[key]+=1;lows[key]=min(lows.get(key,N),N)
qs=defaultdict(list)
for (q,r),freq in hits.most_common(n):
    qs[q].append((lows[q,r],r,price(r)))
def make(keys):
    if not keys:return '.nil'
    i=len(keys)//2;k=keys[i]
    bands='['+','.join('⟨%s,%s,%s⟩'%b for b in sorted(qs[k]))+']'
    return '(.node '+str(k)+' '+bands+' '+make(keys[:i])+' '+make(keys[i+1:])+')'
decl='\nnamespace FleetCertificate.SharedPrice\nopen W20ShortFactorDispatch\nprivate def hotTable : PriceTree := '+make(sorted(qs))+'''
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hotTable_valid : treeValid isComposite hotTable = true := by decide +kernel
#print axioms hotTable_valid
def hotLeaf : State → Bool := cachedLeaf isComposite hotTable
theorem hotLeaf_eq (s : State) : hotLeaf s = leafOKLinearDirect isComposite s :=
  cachedLeaf_eq _ _ hotTable_valid s
#print axioms hotLeaf_eq
end FleetCertificate.SharedPrice
'''
raw=(W/'verifier-w20/bounded-104-next/probe.lean').read_text()
start=raw.index('namespace FleetCertificate.NumericBounded')
base=raw[:start]; tail=raw[start:].replace('NumericBounded','NumericSharedPrice').replace('bounded_eager_fused_direct_plan_104','shared_bounded_plan_104').replace('(leafOKLinearDirect isComposite)','SharedPrice.hotLeaf')
src=base+(HERE/'CertificateSharedPrice.lean').read_text().removeprefix('import Mathlib')+decl+tail
folder=W/('verifier-w20/shared-price-'+str(n));folder.mkdir(exist_ok=True)
(folder/'probe.lean').write_text(src)
(p:=HERE/('SharedPriceBands'+str(n)+'.lean')).write_text('import Mathlib\n'+decl)
request=json.loads((W/'verifier-w20/bounded-104-next/probe_request.json').read_text());request.update(source_sha256=hashlib.sha256(src.encode()).hexdigest(),purpose=f'Verify the generic interval price cache, all {n} static price entries, and the 104-node bounded kernel computation; no full-root or target claim.',requested_helper_axiom_reports=['FleetCertificate.SharedPrice.hotTable_valid','FleetCertificate.SharedPrice.hotLeaf_eq','FleetCertificate.NumericSharedPrice.shared_bounded_plan_104'])
(folder/'probe_request.json').write_text(json.dumps(request,indent=2)+'\n')
print(len(src.encode()),request['source_sha256'],len(decl.encode()),sum(h for _,h in hits.most_common(n)))
