"""Render this worker's immutable PR packet only from a matching official acceptance.

This command creates local files. It does not push, open, merge or retry a PR.
Usage: python3 -I prepare_publish.py RESULTS PROOF.lean OUTPUT_DIR
"""
from pathlib import Path
import argparse, base64, hashlib, json, re

def check(test,msg):
    if not test:raise ValueError(msg)

def sha(data):return hashlib.sha256(data).hexdigest()

def readj(d,p):return json.loads((d/p).read_text())

def build(d,src,provenance=None,cli_publisher=False):
    result=readj(d,'result.json'); verdict=readj(d,'verdict.json'); req=readj(d,'request.json')
    check(result.get('official_checked') is True and result.get('status')=='official_checked','missing accepted official result')
    check(result.get('official_checker_exit_code')==0 and result.get('official_verdict')==verdict.get('verdict')=='accepted','checker did not accept')
    check(result['github_sha']==result['evidence_commit'] and re.fullmatch('[0-9a-f]{40}',result['evidence_commit']),'evidence identity')
    check(sha((d/'verdict.json').read_bytes())==result['verdict_sha256'],'verdict hash')
    for line in (d/'SHA256SUMS').read_text().splitlines():
        expected,rel=line.split(None,1);rel=rel.lstrip(' *');p=(d/rel).resolve()
        check(p.is_relative_to(d.resolve()) and sha(p.read_bytes())==expected,'archive content hash: '+rel)
    digest=sha(src.read_bytes());check(result['proof_sha256']==req['proof_sha256']==digest,'source mismatch')
    check(req['checker_commit']==result['checker_commit'] and req['formal_commit']==result['formal_commit'],'base/toolchain mismatch')
    check(result['axioms']==sorted(set(result['axioms'])) and set(result['axioms'])<={'propext','Classical.choice','Quot.sound'},'axiom list')
    target=req['target_id']; lint=req['expected_lint']; rel='proofs/'+target+'.lean'
    check(result['target_id']==target and lint['file']==rel and lint['theorem']=='OMA.solution','different theorem')
    inv=readj(d,'official-check.invocation.json'); check(inv['argv'][0:3]==['bash','tools/check.sh',rel] and not inv['timed_out'],'checker invocation')
    before=readj(d,'checker-before.json');after=readj(d,'checker-after.json');check(before==after,'checker changed')
    tree=result.get('clean_submission_tree')
    if tree is not None:
        check(tree==readj(d,'clean-submission-tree.json'),'clean branch record differs after checker')
        for field in ('parent','base_tree','tree'):
            check(re.fullmatch('[0-9a-f]{40}',tree[field]),'invalid clean '+field)
        check(tree['parent']==result['checker_commit'] and tree['base_tree']!=tree['tree'],'clean parent or tree mismatch')
        git_blob=hashlib.sha1(b'blob '+str(len(src.read_bytes())).encode()+b'\0'+src.read_bytes()).hexdigest()
        check(tree['only_change']=={'path':rel,'status':'A','blob':git_blob},'not the exact singleton proof patch')
        check(digest==tree['proof_sha256'] and tree['branch']=='batch/erdos1052-force383-w20','clean branch source or name mismatch')

    urls='https://github.com/tharunekam/math-work/actions/runs/'+str(int(result['github_run_id']))
    title='[batch] Erdős 1052: force 383 in the residual prime support'
    body=f"""Solves the registered step `{target}` with the canonical hypotheses and conclusion unchanged.

If 383 is absent, the upstream reduction leaves two cases according to whether 281 occurs. In each case a minimum residual prime gives a finite divisibility branch. The terminal-prime product bounds exclude the two initial states; the remaining small-prime argument gives the bound 414 for every other member except 127 and 383.

The sole submission file is `{rel}`, SHA-256 `{digest}`. Its `OMA.solution` declaration has exact type `{lint['target']}`.

**Verification:** [full official checker receipt]({urls}), evidence commit `{result['evidence_commit']}`, checker base `{result['checker_commit']}`, Formal Conjectures `{result['formal_commit']}`, {result['lean_version']}. Canonical lint and `bash tools/check.sh {rel} <verdict.json>` passed; checker exit 0 and verdict `accepted`. Reported axioms: {', '.join(result['axioms']) or 'none'}.

This closes the stated reduction step of Erdős 1052; it does not claim the parent conjecture or prize.
"""
    pre=next(p for p in req['prerequisites'] if p['path']==lint['prerequisite'])
    manifest={'target_id':target,'relative_path':rel,'source_sha256':digest,'official_run':urls,'official_evidence_commit':result['evidence_commit'],'checker_base':result['checker_commit'],'formal_commit':result['formal_commit'],'immediate_prerequisite':pre,'target_type':lint['target'],'axioms':result['axioms'],'pr_target':'lefttosolve2/open-math-agents:main','pr_title':title,'publication_state':'VERIFIED_PACKET_NOT_SUBMITTED'}
    if tree is not None:
        if provenance is None:
            check(cli_publisher,'a direct publication needs the prepared fork commit receipt')
            manifest['publication_state']='READY_FOR_PUBLISH'
            manifest['publisher_next_action']='Create the one-file commit on the verified parent, confirm its tree matches checked_submission_tree, then push the branch and create the batch PR.'
        else:
            prov=json.loads(provenance.read_text()); gitcheck=prov['verification']; obj=base64.b64decode(prov['commit_object_base64'],validate=True)
            commit=hashlib.sha1(b'commit '+str(len(obj)).encode()+b'\0'+obj).hexdigest()
            header=obj.split(b'\n\n',1)[0].splitlines()
            check(prov['status']=='PREPARED_COMMIT_PROVENANCE_VERIFIED' and commit==gitcheck['head'],'fork commit identity')
            check(header[0]==('tree '+tree['tree']).encode() and [v.decode()[7:] for v in header if v.startswith(b'parent ')]==[tree['parent']],'fork parent or tree mismatch')
            check(gitcheck['changed_paths']==1 and gitcheck['mode']=='100644' and gitcheck['path']==rel and gitcheck['git_blob']==tree['only_change']['blob'],'fork patch differs from checked proof')
            check(gitcheck['bytes']==len(src.read_bytes()) and gitcheck['sha256']==digest,'fork content differs from checked source')
            manifest['verified_fork_commit']=commit
        manifest['checked_submission_tree']=tree
        body+=f"\nThe clean submission branch was verified at parent `{tree['parent']}` with tree `{tree['tree']}`; its only change is the proof file above.\n"
    return title,body,manifest

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('receipt',type=Path);a.add_argument('proof',type=Path);a.add_argument('output',type=Path);a.add_argument('--commit-provenance',type=Path);a.add_argument('--cli-publisher',action='store_true');args=a.parse_args()
    title,body,manifest=build(args.receipt,args.proof,args.commit_provenance,args.cli_publisher)
    args.output.mkdir(parents=True,exist_ok=True)
    for name,data in [('pr-title.txt',title+'\n'),('pr-body.md',body),('publication-manifest.json',json.dumps(manifest,indent=2)+'\n')]:
        (args.output/name).write_text(data)
