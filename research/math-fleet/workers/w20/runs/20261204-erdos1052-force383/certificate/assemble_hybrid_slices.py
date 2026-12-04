"""Assemble both exact root certificates with the two checked leaf predicates."""
from pathlib import Path
import argparse
import hashlib
import json
import re

import assemble_grouped_candidate as grouped
import assemble_solution as common
from generate_linear_plan import LinearTree
from generate_sibling_slices import emit_slices
from prepare_combined_fast import COMP, HOT
from prune_grouped_prelude import EXPECTED, FROZEN, PLAN, prune_prelude


ROOT=common.ROOT
C=ROOT/"certificate"
REFERENCE=ROOT.parent/"verifier-w20/combined-fast-with281-slices96"
DATA=ROOT/"mathematics/cache-coarse-sum-plans"

# These comments restate ordinary helper signatures or earlier implementation
# decisions. Mathematical descriptions of the residual forest, reserved
# factors, and two leaf inequalities are retained ahead of the compact plan.
OPTIONAL_DOCS = """
all_true_of_mem exists_two_pow_mul_odd chargeCheck_of_upper_bound
linearChecks collectValidChildren_eq eagerChildrenWith bounded_eraseDups_filter
forceChildNat forceChildTokens Witness.choice_abundance State.beyond_cutoff
divisorList removeCost choiceRange scan dyadicIndex_le parent_lower
weighted_erase_cap terminal_charge_erase_le cancel_reserved_nine ratio_identity
ratio_lower dyadic_spacing odd_cost_product_dvd card_le_primeFactors_product
card_le_prime_token_count odd_component_dvd rounded_fold_ratio_bound
subset_product_le primeWeight_eq_of_prime_tokens one_add_sum_le_prod
linear_reciprocal_bound linear_two_factors_pay floor_eq_in_interval
Witness.false_of_nonpure_cap chargeCheck_bound collectValidChildren choiceActiveAt
truncatedDivisors_eq prime_successor_growth
""".split()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prelude(frozen):
    prefix,plan=frozen.split(PLAN,1)
    summary=f"""/-!
# The force383 reduction

After the forced primes are removed, a counterexample satisfies one of two
residual balances. A forest of prime successors bounds each Euler product.
Composite terminal costs use two prime factors. Pure terminal costs use a finite
Mersenne list and a convergent tail. A cached additive estimate or a rounded
product closes each leaf. Each branch checks the complete ordered list of
candidates admitted by the divisor and abundance bounds.

The reduction `{common.TARGET_ID}` was read at revision
`{common.CHECKER_COMMIT}`.
-/"""
    prefix,n=re.subn(r"/-!.*?-/",lambda _:summary,prefix,count=1,flags=re.S)
    assert n==1
    ending=plan[plan.index("end FleetCertificate.ForestChunks\n")+len("end FleetCertificate.ForestChunks\n"):]
    anchor="section\n\nnamespace FleetCertificate.SharedPrice\nopen W20ShortFactorDispatch\nprivate def hotTable"
    assert prefix.count(anchor)==1
    before,after=prefix.split(anchor)
    close="end FleetCertificate.SharedPrice\n"
    assert close in after
    after=after.replace(close,HOT+"\n"+close,1)
    components=[]
    for name in COMP:
        text,origin=common.sanitize(C/name)
        before+=grouped.asm.section(text)
        components.append(origin)
    return before+anchor+after,ending,components


def programs():
    records=json.loads((DATA/"manifest.json").read_text())["programs"]
    trees=[]
    info=[]
    for row in records:
        label=row["root"]
        tree=LinearTree(label)
        baseline=tree.code
        code=(DATA/(label+".ops")).read_bytes()
        assert tree.digest==row["base_sha256"] and digest(code)==row["ops_sha256"]
        assert len(baseline)==len(code)==row["nodes"]
        for prior,next_op in zip(baseline,code,strict=True):
            assert (prior==0 and next_op in (0,1)) or (prior>=2 and prior==next_op)
        assert code.count(0)==row["counts"]["hybrid_leaves"]
        assert code.count(1)==row["counts"]["full_fallback"]
        info.append(dict(root=label,initial_state=tree.states[0],nodes=len(code),
            baseline_sha256=tree.digest,retagged_sha256=digest(code),
            additive_leaves=code.count(0),full_leaves=code.count(1),branches=sum(op>=2 for op in code)))
        tree.code=code
        tree.digest=digest(code)
        trees.append(tree)
    assert [t.label for t in trees]==list(grouped.ROOTS)
    return trees,info


def header():
    source=(REFERENCE/"probe.lean").read_bytes()
    manifest=json.loads((REFERENCE/"manifest.json").read_text())
    assert digest(source)==manifest["source_sha256"]
    text=PLAN+source.decode().split(PLAN,1)[1].split("/-- Zero occupies one bit.",1)[0]
    text="\n".join(l for l in text.splitlines() if not l.startswith("#print"))+"\n"
    for name in ("SharedPrice.hotHybridPureLeaf_sound sm","SharedPrice.hotPureLeaf_sound sm",
            "eagerChildrenWith (childrenCombinedFast isComposite)","childrenCombinedFast_eq isComposite"):
        assert name in text
    return text,manifest["source_sha256"]


def fit_comments(source):
    excess=len(source.encode())-common.LIMIT
    if excess<=0:
        return source,[]
    prefix,tail=source.split(PLAN,1)
    comments={}
    for match in re.finditer(r"(?ms)^/--.*?-/[ \t]*\n",prefix):
        if match[0].count("/-")!=1:
            continue
        declaration=re.match(r"\s*(?:private\s+)?(?:def|theorem)\s+([\w.']+)",prefix[match.end():])
        if declaration:
            name=declaration[1]
            if name in OPTIONAL_DOCS:
                assert name not in comments
                comments[name]=match
    selected=[]
    savings=0
    for name in OPTIONAL_DOCS:
        if name in comments:
            m=comments[name]
            selected.append((name,m))
            savings+=len(m[0].encode())
        if savings>=excess+256:
            break
    for name,m in sorted(selected,key=lambda x:x[1].start(),reverse=True):
        prefix=prefix[:m.start()]+prefix[m.end():]
    result=prefix+PLAN+tail
    def active(text):
        return re.sub(r"\s+"," ",common.lexical_transform(text,mask=True)[0]).strip()
    assert active(result)==active(source)
    return result,[dict(declaration=name,bytes=len(m[0].encode()),sha256=digest(m[0].encode()))
                  for name,m in selected]


def assemble(limit):
    frozen=(FROZEN/"proof.lean").read_bytes()
    assert digest(frozen)==EXPECTED
    prefix,ending,components=prelude(frozen.decode())
    head,reference=header()
    trees,programs_info=programs()
    forest,coverage=emit_slices(trees,limit,head,grouped.PACKED,grouped.encode,False)
    assert forest.count("checkPlan L L B")==1
    forest=forest.replace("checkPlan L L B","checkPlan L0 L1 B")
    assert "theorem no383_initial_absent : ¬ Counterexample a0 := ha0" in forest
    assert "theorem with281_initial_absent : ¬ Counterexample b0 := hb0" in forest
    ref_matches=False
    if limit==96:
        root_head="private def b0 : State := with281Initial"
        root_end="end FleetCertificate.ForestChunks"
        actual=forest.split(root_head,1)[1].split(root_end,1)[0]
        reference_source=(REFERENCE/"probe.lean").read_text()
        original=reference_source.split(root_head,1)[1].split(root_end,1)[0]
        filtered="\n".join(l for l in original.splitlines() if not l.startswith("#print"))
        assert actual.strip()==filtered.strip()
        ref_matches=True
    unpruned=prefix+forest+ending
    source,removed=prune_prelude(unpruned)
    source,remarks=fit_comments(source)
    return source,dict(status="UNVERIFIED_EXACT_ASSEMBLY",source_bytes=len(source.encode()),
        source_sha256=digest(source.encode()),remaining_size_bytes=common.LIMIT-len(source.encode()),
        reproduce=f"python w20-force383/certificate/assemble_hybrid_slices.py --limit {limit}",
        generator_inputs={n:digest((C/n).read_bytes()) for n in (
            "assemble_hybrid_slices.py","assemble_grouped_candidate.py","generate_linear_plan.py",
            "generate_sibling_slices.py","prepare_combined_fast.py","prune_grouped_prelude.py",
            "assemble_solution.py","assemble_linear_solution.py")},
        canonical_target=common.TARGET_ID,target_type=common.TARGET_TYPE,
        source_parent_sha256=EXPECTED,with281_reference_sha256=reference,
        with281_all_split_declarations_match_reference=ref_matches,
        production_child_proof_sha256=digest((C/"CertificateCombinedFast.lean").read_bytes()),
        opcode_manifest_sha256=digest((DATA/"manifest.json").read_bytes()),
        exact_root_composition_sha256=digest(ending.encode()),packed_forest_sha256=digest(forest.encode()),
        components=components,unpruned_bytes=len(unpruned.encode()),
        omitted_signature_comments=remarks,comment_pruning_preserves_active_tokens=True,
        removed=[dict(name=d.full_name,body_sha256=d.signature,
            bytes=len(unpruned[d.start:d.end].encode())) for d in removed],
        root_programs=programs_info,group_limit=limit,coverage=coverage,
        filter="eagerChildrenWith (childrenCombinedFast W20ShortFactorDispatch.isComposite)",
        primary_leaf="FleetCertificate.SharedPrice.hotHybridPureLeaf",
        fallback_leaf="FleetCertificate.SharedPrice.hotPureLeaf",
        kernel_accepted=False,exact_target_acceptance=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit",type=int,default=96)
    args=parser.parse_args()
    source,m=assemble(args.limit)
    if m["remaining_size_bytes"]<0:
        raise ValueError(f'{m["source_bytes"]} bytes, {-m["remaining_size_bytes"]} over the limit')
    m["static_screen"]=common.static_checks(source)
    dest=ROOT/"assembled"/f"both-hybrid-combined-slices{args.limit}-pruned"
    dest.mkdir(exist_ok=True)
    (dest/"proof.lean").write_bytes(source.encode())
    (dest/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    print(json.dumps(dict(directory=str(dest),size=m["source_bytes"],sha256=m["source_sha256"],
        spare=m["remaining_size_bytes"],nodes=sum(r["nodes"] for r in m["root_programs"]),
        groups=m["coverage"]["groups"],splits=m["coverage"]["splits"])))


if __name__=="__main__":
    main()
