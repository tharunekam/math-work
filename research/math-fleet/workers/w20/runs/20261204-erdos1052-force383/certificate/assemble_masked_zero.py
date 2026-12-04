"""Assemble both exact root exclusions using zero-scan/adaptive leaves and checked exponent lists.

Produces an independent exact candidate and two optionally runnable research
roots, without mutating the frozen official3 candidate. All roots and tag
streams have explicit provenance; no Python assertion supplies a Lean proof.
"""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,subprocess,sys
import assemble_hybrid_slices as H
import assemble_grouped_candidate as G
import assemble_solution as A
from generate_linear_plan import LinearTree
from generate_sibling_slices import emit_slices
from opcode_prefix import PACKED_PREFIX,encode_prefix,shorten_private_names,SHORT
from prune_grouped_prelude import EXPECTED,FROZEN,PLAN,prune_prelude

R=A.ROOT;C=R/'certificate';W=R.parent;DATA=R/'mathematics/zero-scan-plans'
OFFICIAL3=R/'assembled/both-hybrid-combined-slices96-pruned'
OFFICIAL3_SHA='9eb627e33acc125024c18639a52ff51dd33b12580da5184e41dcfdf58e4075c4'
EXTRA=['CertificatePowerBands.lean','CertificateCoverChildren.lean','PowerBands100.lean','PowerBandCombined.lean','CertificateZeroScan.lean','SharedHotZeroScan.lean']
sha=lambda x:sha256(x).hexdigest()


def research_prelude():
    """Use the Mathlib-only source already accepted by the pinned research driver.

    The official prelude also contains canonical OMA root-integration lemmas.
    Replacing its first line alone would therefore not yield a research root.
    """
    receipt=R/'receipts/zero751-47308066538/probe.lean'
    raw=receipt.read_bytes();assert sha(raw)=='405e9feffa73ca69864ce64b280ba27375ad8a348475d78ae842dbe8528519ba'
    pre=raw.decode().split(PLAN,1)[0];assert pre.startswith('import Mathlib\n')
    assert 'OMA.' not in pre and 'import OMAReductions' not in pre
    for name in EXTRA[:4]:
        text=(C/name).read_text().removeprefix('import Mathlib\n');pre+='\nsection\n'+text+'\nend\n'
    return pre


def prepare_local(d):
    """Invoke the copied hosted driver's actual prepare entry point, fail closed."""
    rel=d.relative_to(W);cmd=[sys.executable,str(rel/'probe_driver.py'),'prepare','--packet',str(rel)]
    env=dict(os.environ);env.pop('GITHUB_OUTPUT',None)
    result=subprocess.run(cmd,cwd=W,capture_output=True,text=True,env=env,check=False)
    record={'kind':'local hosted-driver input preparation, NOT Lean verification','argv':cmd,
       'exit_code':result.returncode,'stdout':result.stdout,'stderr':result.stderr,
       'request_sha256':sha((d/'probe_request.json').read_bytes()),'source_sha256':sha((d/'probe.lean').read_bytes()),
       'driver_sha256':sha((d/'probe_driver.py').read_bytes())}
    (d/'preflight.json').write_text(json.dumps(record,indent=2)+'\n')
    if result.returncode:raise RuntimeError(str(rel)+': '+result.stderr+result.stdout)
    return record


def inputs():
    assert sha((OFFICIAL3/'proof.lean').read_bytes())==OFFICIAL3_SHA
    frozen=(FROZEN/'proof.lean').read_bytes();assert sha(frozen)==EXPECTED
    prefix,ending,components=H.prelude(frozen.decode())
    old='A cached additive estimate or a rounded\nproduct closes each leaf.'
    new='A conservative floor, an additive estimate, or a rounded\nproduct closes each leaf. Short lists of dyadic exponents omit only certified composites.'
    assert old in prefix;prefix=prefix.replace(old,new,1)
    for name in EXTRA:
        text,origin=A.sanitize(C/name);prefix+=G.asm.section(text);components.append(origin)
    head,ref=H.header()
    head=head.replace('private def L0 := SharedPrice.hotHybridPureLeaf','private def L0 := SharedPrice.hotZeroScanPureLeaf').replace('private def L1 := SharedPrice.hotPureLeaf','private def L1 := SharedPrice.hotAdaptivePureLeaf').replace('(SharedPrice.hotHybridPureLeaf_sound sm)','(SharedPrice.hotZeroScanPureLeaf_sound sm)').replace('(SharedPrice.hotPureLeaf_sound sm)','(SharedPrice.hotAdaptivePureLeaf_sound sm)')
    head=head.replace('private def B := eagerChildrenWith (childrenCombinedFast isComposite)','private def B := eagerChildrenWith PowerBands.maskedChildren')
    a=head.index(' := by',head.index('private theorem B_sound '));z=head.index('\nprivate theorem sm',a)
    head=head[:a]+''' := by
  have h : PowerBands.maskedChildren s = some cs :=
    (eagerChildrenWith_eq PowerBands.maskedChildren s).symm.trans accepted
  exact PowerBands.maskedChildren_sound s cs h bad
'''+head[z:]
    metadata=json.loads((DATA/'manifest.json').read_text());trees=[]
    for row in metadata['programs']:
        label=row['root'];t=LinearTree(label);raw=(DATA/(label+'.ops')).read_bytes()
        assert t.digest==row['source_ops_sha256'] and sha(raw)==row['ops_sha256']
        assert len(raw)==len(t.code)==row['nodes']
        assert all((a==0 and b in (0,1)) or (a>=2 and b==a) for a,b in zip(t.code,raw,strict=True))
        assert raw.count(0)==row['zero_leaves'] and raw.count(1)==row['hybrid_leaves']+row['full_leaves']
        t.code=raw;t.digest=sha(raw);trees.append(t)
    assert [t.label for t in trees]==['no281','with281']
    return prefix,ending,head,components,metadata,trees


def forest(trees,head,limit,research):
    text,coverage=emit_slices(trees,limit,head,PACKED_PREFIX,encode_prefix,research)
    assert text.count('checkPlan L L B')==1
    text=text.replace('checkPlan L L B','checkPlan L0 L1 B')
    out=shorten_private_names(text)
    return out,coverage,len(text.encode())-len(out.encode())


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=96);ap.add_argument('--no-research',action='store_true');ap.add_argument('--research-only',action='store_true');args=ap.parse_args();limit=args.limit;assert 1<=limit<=96
    prefix,ending,head,components,metadata,trees=inputs();full,coverage,namesaved=forest(trees,head,limit,False)
    assert 'theorem no383_initial_absent : ¬ Counterexample a0 := ha0' in full
    assert 'theorem with281_initial_absent : ¬ Counterexample b0 := hb0' in full
    unpruned=prefix+full+ending;source,dropped=prune_prelude(unpruned);source,remarks=H.fit_comments(source);pre=source.split(PLAN,1)[0];raw=source.encode();assert len(raw)<=A.LIMIT
    assert source.endswith(ending) and sha(ending.encode())==json.loads((OFFICIAL3/'manifest.json').read_text())['exact_root_composition_sha256']
    assert PLAN+source.split(PLAN,1)[1]==full+ending
    screen=A.static_checks(source);dest=R/'assembled'/f'both-masked-zero-prefix-slices{limit}';dest.mkdir(exist_ok=True)
    write_exact=not args.research_only and not (dest/'proof.lean').exists()
    if write_exact:
        (dest/'proof.lean').write_bytes(raw);request=json.loads((OFFICIAL3/'request.json').read_text());request['proof_sha256']=sha(raw);(dest/'request.json').write_text(json.dumps(request,indent=2)+'\n');(dest/'elan-init.sh').write_bytes((OFFICIAL3/'elan-init.sh').read_bytes())
    else:assert (dest/'proof.lean').read_bytes()==raw,'Refusing to modify an existing exact candidate'
    rootfiles=[]
    if not args.no_research:
        for t in trees:
            treebody,met,sav=forest([t],head,limit,True)
            research=(research_prelude()+'\n#print axioms FleetCertificate.PowerBands.maskedChildren_sound\n#print axioms FleetCertificate.SharedPrice.hotZeroScanPureLeaf_sound\n#print axioms FleetCertificate.SharedPrice.hotAdaptivePureLeaf_sound\n'+treebody+'\nend\n').encode();d=W/'verifier-w20'/f'masked-zero-prefix-{t.label}-slices{limit}';d.mkdir(exist_ok=True);(d/'probe.lean').write_bytes(research)
            template=W/'verifier-w20/combined-fast-child751';req=json.loads((template/'probe_request.json').read_text());conclusion='no383_initial_absent' if t.label=='no281' else 'with281_initial_absent';req.update(source_sha256=sha(research),timeout_seconds=1800,purpose=f'Kernel check all {len(t.code)} {t.label} nodes with checked exponent lists, zero/adaptive leaves and compact prefix-coded group obligations of at most {limit}.',requested_helper_axiom_reports=['FleetCertificate.PowerBands.maskedChildren_sound','FleetCertificate.SharedPrice.hotZeroScanPureLeaf_sound','FleetCertificate.SharedPrice.hotAdaptivePureLeaf_sound','FleetCertificate.ForestChunks.'+conclusion]);(d/'probe_request.json').write_text(json.dumps(req,indent=2)+'\n')
            for n in ('driver.py','probe_driver.py','elan-init.sh'):(d/n).write_bytes((template/n).read_bytes())
            checked=prepare_local(d);row={'root':t.label,'nodes':len(t.code),'source_sha256':sha(research),'source_bytes':len(research),'directory':str(d.relative_to(W)),'state':t.states[0],'status':'PREPARE_PASSED_NOT_KERNEL_CHECKED','group_limit':limit,'groups':met['groups'],'splits':met['splits'],'program_sha256':t.digest,'prepare_exit_code':checked['exit_code'],'research_import':'Mathlib'};(d/'manifest.json').write_text(json.dumps(row,indent=2)+'\n');rootfiles.append(row)
    m={'status':'UNVERIFIED_EXACT_ASSEMBLY','source_bytes':len(raw),'source_sha256':sha(raw),'remaining_size_bytes':A.LIMIT-len(raw),'reproduce':f'python w20-force383/certificate/assemble_masked_zero.py --limit {limit}','frozen_official3_sha256':OFFICIAL3_SHA,'canonical_target':A.TARGET_ID,'target_type':A.TARGET_TYPE,'canonical_root_composition_sha256':sha(ending.encode()),'exact_upstream_statement_unchanged':True,'kernel_accepted':False,'exact_target_acceptance':False,'forest_sha256':sha(full.encode()),'source_input_module':{name:sha((C/name).read_bytes()) for name in EXTRA},'assembler_sources':{n:sha((C/n).read_bytes()) for n in ('assemble_masked_zero.py','assemble_hybrid_slices.py','opcode_prefix.py','generate_sibling_slices.py','prune_grouped_prelude.py','assemble_solution.py')},'opcode_manifest_sha256':sha((DATA/'manifest.json').read_bytes()),'programs':metadata['programs'],'coverage':coverage,'group_limit':limit,'static_screen':screen,'removed_unreferenced_declarations':[d.full_name for d in dropped],'omitted_redundant_comments':remarks,'private_helper_renamings':SHORT,'private_name_savings_bytes':namesaved,'components':components,'research_packets':rootfiles}
    if write_exact:(dest/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
    if rootfiles:(W/'verifier-w20/masked-zero-roots-preflight.json').write_text(json.dumps({'exact_source_sha256':sha(raw),'generator_sha256':sha(Path(__file__).read_bytes()),'research':rootfiles},indent=2)+'\n')
    print(json.dumps({'directory':str(dest.relative_to(W)),'source_bytes':len(raw),'source_sha256':sha(raw),'spare':A.LIMIT-len(raw),'name_savings':namesaved,'groups':coverage['groups'],'splits':coverage['splits'],'research':rootfiles},indent=2))
if __name__=='__main__':main()
