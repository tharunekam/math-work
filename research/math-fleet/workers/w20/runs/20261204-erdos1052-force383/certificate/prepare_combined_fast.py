"""Prepare 593-node and complete no281 semantic research packets with cached two-tier leaves."""
from pathlib import Path
import hashlib
import json
import re
from generate_linear_plan import LinearTree
from generate_forest_chunks import HEADER, emit

C = Path(__file__).resolve().parent
ROOT = C.parent
WORK = ROOT.parent
BASE = ROOT/'receipts/child751-47304100828/probe.lean'
COMP = ['CertificateTruncatedDivisors.lean','CertificateAbundancePredicate.lean',
        'CertificateCombinedFast.lean','CertificateCoarseSum.lean','CoarseSumSemanticsV3.lean',
        'CertificateCachedCoarseSum.lean','CachedCoarseSumSemantics.lean']

HOT = '''
def hotHybridPureLeaf (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (cacheCoarseIncrement isComposite hotTable s.lower m)).sum
  let P := ShortPureTable.concretePureTable s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

theorem hotHybridPureLeaf_eq (s : State) :
    hotHybridPureLeaf s = cacheCoarseSumLeaf isComposite hotTable s := by
  simp only [hotHybridPureLeaf, cacheCoarseSumLeaf, ShortPureTable.roundedPure_eq_concretePureTable]

theorem hotHybridPureLeaf_sound (small : smallPureCheck isComposite = true) (s : State)
    (accepted : hotHybridPureLeaf s = true) : ¬ Counterexample s :=
  cacheCoarseSumLeaf_sound isComposite (@W20ShortFactorDispatch.isComposite_sound) small
    hotTable hotTable_valid s ((hotHybridPureLeaf_eq s).symm.trans accepted)
'''


def sha(data):return hashlib.sha256(data).hexdigest()


def main():
    source=BASE.read_text();base,tail=source.split('namespace FleetCertificate.ForestChunks\n',1)
    base=base.removesuffix('section\n\n')
    header=tail.split('private def a1 : State :=',1)[0]
    head='namespace FleetCertificate.ForestChunks\n'+header
    head=head.replace('childrenFusedBounded','childrenCombinedFast').replace('private def L := SharedPrice.hotPureLeaf','private def L0 := SharedPrice.hotHybridPureLeaf\nprivate def L1 := SharedPrice.hotPureLeaf')
    head=head.replace('checkPlan L L B','checkPlan L0 L1 B').replace('checkPlan_sound Counterexample L L B','checkPlan_sound Counterexample L0 L1 B')
    old='    (SharedPrice.hotPureLeaf_sound sm)\n    (SharedPrice.hotPureLeaf_sound sm)';assert old in head
    head=head.replace(old,'    (SharedPrice.hotHybridPureLeaf_sound sm)\n    (SharedPrice.hotPureLeaf_sound sm)')
    anchor='section\n\nnamespace FleetCertificate.SharedPrice\nopen W20ShortFactorDispatch\nprivate def hotTable';assert base.count(anchor)==1
    a,z=base.split(anchor)
    pieces=[];records=[]
    for name in COMP:
        raw=(C/name).read_bytes();text=raw.decode().removeprefix('import Mathlib\n');pieces.append('\nsection\n'+text+'\nend\n');records.append({'file':name,'bytes':len(raw),'sha256':sha(raw)})
    z=z.replace('end FleetCertificate.SharedPrice\n',HOT+'\nend FleetCertificate.SharedPrice\n',1)
    base=a+''.join(pieces)+anchor+z+'\n#print axioms FleetCertificate.childrenCombinedFast_eq\n#print axioms FleetCertificate.SharedPrice.hotHybridPureLeaf_sound\n'
    tree=LinearTree('no281');original=tree.digest;tree.code=(ROOT/'mathematics/cache-coarse-sum-plans/no281.ops').read_bytes();tree.digest=sha(tree.code)
    assert tree.digest=='56f45b5e3c80476308a9fb0e1b5e6ebb1c7daa35ab0276ed0c8d9b59dc478c81' and len(tree.code)==6889
    reports=[]
    for name,start,limit in [('combined-fast-child751',1,96),('combined-fast-no281',0,96)]:
        raw,stats=emit([tree],limit,starts={'no281':start});txt=raw.decode();assert txt.startswith(HEADER);txt=txt[len(HEADER):];lines=[]
        for l in txt.splitlines():
            lines.append(l)
            m=re.match(r'private theorem ([gh]a\d+) :',l)
            if m and (int(re.search(r'\d+',m[1])[0])%8==0):lines.append('#print axioms '+m[1])
            if l.startswith('theorem no281_child751_absent') or l.startswith('theorem no383_initial_absent'):
                lines.append('#print axioms '+l.split()[1]);final=l.split()[1]
        src=(base+'\nsection\n'+head+'\n'.join(lines)+'\nend\n').encode();out=WORK/'verifier-w20'/name;out.mkdir(exist_ok=True);(out/'probe.lean').write_bytes(src)
        stop=tree.tails[start];ops=tree.code[start:stop];report={'status':'PREPARED_NOT_KERNEL_CHECKED','source_sha256':sha(src),'source_bytes':len(src),'root':'no281','slice':[start,stop],'nodes':len(ops),'group_limit':limit,'hybrid_leaves':ops.count(0),'full_leaves':ops.count(1),'branches':sum(v>=2 for v in ops),'slice_sha256':sha(ops),'base_receipt':str(BASE.relative_to(ROOT)),'base_sha256':sha(source.encode()),'components':records,'old_root_sha256':original,'retagged_root_sha256':tree.digest,'obligations':stats['roots'][0],'final_theorem':'FleetCertificate.ForestChunks.'+final,'serial_driver_sha256':sha((C/'Numeric7.probe_driver.py').read_bytes())}
        (out/'manifest.json').write_text(json.dumps(report,indent=2)+'\n');template=WORK/'verifier-w20/no281-grouped-bounded-literal-96-cached-shared100-child751';req=json.loads((template/'probe_request.json').read_text());req.update(source_sha256=sha(src),timeout_seconds=1800,purpose=f'Check {len(ops)} no281 states with cached additive/full leaf tags, specialized pure prices, truncated divisors and forced abundance threshold.',requested_helper_axiom_reports=['FleetCertificate.childrenCombinedFast_eq','FleetCertificate.SharedPrice.hotHybridPureLeaf_sound','FleetCertificate.ForestChunks.'+final]);(out/'probe_request.json').write_text(json.dumps(req,indent=2)+'\n')
        for f in ('driver.py','elan-init.sh'):(out/f).write_bytes((template/f).read_bytes())
        (out/'probe_driver.py').write_bytes((C/'Numeric7.probe_driver.py').read_bytes());reports.append({'folder':str(out.relative_to(WORK)),**{k:report[k] for k in ('nodes','source_bytes','source_sha256','hybrid_leaves','full_leaves','branches','obligations')}})
    print(json.dumps(reports,indent=2))

if __name__=='__main__':main()
