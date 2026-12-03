"""Audit the real Actions artifact from the w01 MO 364725 R2 checker job."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
SOURCE = 'reductions/mo-364725.R2.lean'
SOURCE_SHA = 'f04d09ab6fce885f36121911e92c78148aa7b074cbe660397aef5e276dae8258'
SOURCE_BLOB = '8aa2c0a7fbe7863b060425fa2d319b89d016b073'
EVIDENCE_HEAD = '4f717f93c9e8d931a3060d7e85e4ea2cc0d3760d'
CHECKER_HEAD = 'c8ca5c5c0436b9a20870fd1f73e4166c827d9e64'
STATEMENT = 'statements/mo-364725.lean'
STATEMENT_BLOB = '94f33fe0d27ee2528a59907c08ccc93217e8ae62'
FORMAL_HEAD = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB_HEAD = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN_HEAD = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
WORKFLOW_SHA = '34865ad28ccaef3945d81bbeb370c6975bface929cbc647a27c24a384ca2be9f'
MANIFEST_SHA = 'eb69d756fb3b21f560b427490b1abc0033c94a8ec4ef2faf186471a9a5f96fe4'
THEOREM = 'OMA.R_mo_364725_R2.main'
AXIOMS = f"'{THEOREM}' depends on axioms: [propext, Classical.choice, Quot.sound]"
CHECKPOINT = PROJECT/'refined-reduction-candidate/checkpoint-f04d09ab6fce'
PREP = PROJECT/'refined-official-prep'
EXPECTED_RECORDS = [
    'evidence-head.txt', 'checker-head.txt', 'formal-head.txt', 'mathlib-head.txt',
    'lean-version.txt', 'submission-manifest.json', 'submission-sha256.txt',
    'target-ls-tree.txt', 'statement-ls-tree.txt', 'checker-sha256.txt',
    'check-exit-code.txt', 'check.log', 'verdict.json',
]

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def record(path, raw):
    """Keep reruns byte-idempotent and never overwrite different evidence."""
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != raw:
            raise ValueError(f'Existing differing record at {path}')
    else:
        with path.open('xb') as stream:
            stream.write(raw)

def audit(args):
    raw_zip = args.zip.read_bytes()
    archive_sha = sha(raw_zip)
    out = args.out or HERE/'result'/archive_sha
    upload_sha = args.actions_digest.removeprefix('sha256:').lower() if args.actions_digest else None
    if upload_sha and not re.fullmatch('[0-9a-f]{64}', upload_sha):
        raise ValueError('Actions digest must be the 64-hex SHA-256 shown by Actions')
    if upload_sha and upload_sha != archive_sha:
        raise ValueError('Actions-provided ZIP digest disagrees with the downloaded bytes')
    record(out/'actions-results.zip', raw_zip)
    with zipfile.ZipFile(io.BytesIO(raw_zip)) as z:
        names = [i.filename for i in z.infolist() if not i.is_dir()]
        if len(set(names)) != len(names):
            raise ValueError('Duplicate archive entry names')
        members = {name:z.read(name) for name in names}
    for name in EXPECTED_RECORDS:
        if name in members:
            record(out/'raw'/name,members[name])

    failures = []
    def require(condition, label):
        if not condition:
            failures.append(label)
    def as_text(name):
        return members.get(name,b'').decode('utf-8',errors='replace')
    def parse_json(name):
        try:
            j = json.loads(members.get(name,b''))
            if not isinstance(j,dict):
                raise ValueError('object expected')
            return j
        except ValueError:
            failures.append(f'Missing or invalid JSON object: {name}')
            return {}
    for name in EXPECTED_RECORDS:
        require(name in members,f'Missing official output: {name}')

    src = (CHECKPOINT/'Draft.lean').read_bytes()
    require(len(src)==97688 and sha(src)==SOURCE_SHA,'Reviewed source size or SHA-256 changed')
    source_blob = hashlib.sha1(b'blob '+str(len(src)).encode()+b'\0'+src).hexdigest()
    require(source_blob==SOURCE_BLOB,'Reviewed source Git blob mismatch')
    require((PREP/SOURCE).read_bytes()==src,'Packaged source differs from frozen reviewed source')
    require(sha((PREP/'w01-mo364725-r2-check.yml').read_bytes())==WORKFLOW_SHA,'Reviewed workflow mismatch')
    manifest_raw = members.get('submission-manifest.json',b'')
    require(sha(manifest_raw)==MANIFEST_SHA and manifest_raw==(PREP/'submission-manifest.json').read_bytes(),
            'Archived manifest differs from the reviewed package')
    manifest = parse_json('submission-manifest.json')
    for key,value in {
        'target':'mo-364725','submission_kind':'reduction','submission_path':SOURCE,
        'submission_sha256':SOURCE_SHA,'submission_bytes':97688,'submission_blob':SOURCE_BLOB,
        'checker_commit':CHECKER_HEAD,'formal_conjectures_commit':FORMAL_HEAD,'mathlib_commit':MATHLIB_HEAD,
        'statement_path':STATEMENT,'statement_blob':STATEMENT_BLOB,'lean_version':'4.33.1','lean_commit':LEAN_HEAD,
    }.items():
        require(manifest.get(key)==value,f'Manifest field mismatch: {key}')
    for name,pin in {'evidence-head.txt':EVIDENCE_HEAD,'checker-head.txt':CHECKER_HEAD,
                    'formal-head.txt':FORMAL_HEAD,'mathlib-head.txt':MATHLIB_HEAD}.items():
        require(as_text(name).strip()==pin,f'Runtime pin mismatch: {name}')
    require(as_text('submission-sha256.txt').split()==[SOURCE_SHA,SOURCE],'Checked file SHA-256 or canonical path mismatch')
    require(members.get('target-ls-tree.txt')==b'','R2 path vacancy not shown at the pinned canonical commit')
    require(as_text('statement-ls-tree.txt').split()==['100644','blob',STATEMENT_BLOB,STATEMENT],
            'Canonical statement tree record mismatch')
    require(bool(re.fullmatch(r'Lean \(version 4\.33\.1, [^,]+, commit '+LEAN_HEAD+r', Release\)',
                              as_text('lean-version.txt').strip())),'Lean release/commit mismatch')
    tool_sums = {}
    for line in as_text('checker-sha256.txt').splitlines():
        mat = re.fullmatch(r'([0-9a-f]{64})\s+(tools/check\.sh|tools/lint\.py|data/catalog\.json)',line)
        require(mat is not None,'Malformed canonical checker-file digest record')
        if mat:
            require(mat[2] not in tool_sums,f'Duplicate checker-file digest for {mat[2]}')
            tool_sums[mat[2]] = mat[1]
    require(set(tool_sums)=={'tools/check.sh','tools/lint.py','data/catalog.json'},'Incomplete canonical checker-file digest records')
    require(as_text('check-exit-code.txt').strip()=='0','Official checker did not exit zero')

    verdict = parse_json('verdict.json')
    fields = {'verdict':'accepted','ok':True,'errors':[],'kind':'open','type':'reduction','polarity':'proof',
              'file':SOURCE,'problem':'mo-364725.R2','target':'type_of% @OMA.S_mo_364725.main',
              'theorem':THEOREM,'decl':'OMA.S_mo_364725.main','prerequisite':STATEMENT,
              'module':'OMAReductions.R_mo_364725_R2','imports':'OMAStatements.S_mo_364725'}
    for key,value in fields.items():
        require(verdict.get(key)==value,f'Official verdict field mismatch: {key}')
    expected_h = json.loads((CHECKPOINT/'lint.json').read_bytes())['result']['hypotheses']
    actual_h = verdict.get('hypotheses')
    exact_h = actual_h==expected_h
    require(exact_h,'The two ordered hypothesis texts differ from the reviewed H1 and H2')
    log = verdict.get('log','')
    lines = log.splitlines() if isinstance(log,str) else []
    trigger = next((i for i in range(len(lines)-1)
                    if re.fullmatch(r'OMA_AUDIT_[0-9a-f]{32}',lines[i]) and lines[i+1]==AXIOMS), None)
    require(trigger is not None,'Missing official audit marker and exact standard-three-axiom report')
    report = {
        'verified':not failures,'failures':failures,'observed_official_verdict':verdict.get('verdict'),
        'zip_sha256':archive_sha,'zip_bytes':len(raw_zip),'actions_upload_digest_matched':bool(upload_sha),
        'provenance':{'retrieved_from':args.artifact_url,'run_url':args.run_url,'job_url':args.job_url,
                      'digest_source':args.digest_source,'actions_reported_sha256':upload_sha},
        'source_sha256':SOURCE_SHA,'source_git_blob':SOURCE_BLOB,'source_bytes':len(src),'source_path':SOURCE,
        'pushed_source_commit':EVIDENCE_HEAD,'canonical_checker_commit':CHECKER_HEAD,'canonical_statement_blob':STATEMENT_BLOB,
        'canonical_tool_digest_records':tool_sums,'formal_conjectures_commit':FORMAL_HEAD,'mathlib_commit':MATHLIB_HEAD,
        'lean_commit':LEAN_HEAD,'theorem':THEOREM,'hypothesis_texts_match_exactly':exact_h,
        'recorded_axiom_line':lines[trigger+1] if trigger is not None else None,
        'raw_verdict_sha256':sha(members['verdict.json']) if 'verdict.json' in members else None,
        'raw_verdict_bytes':len(members['verdict.json']) if 'verdict.json' in members else None,
        'raw_verdict_path':'raw/verdict.json' if 'verdict.json' in members else None,
        'original_zip_path':'actions-results.zip',
        'artifact_entries':{name:{'bytes':len(raw),'sha256':sha(raw)} for name,raw in members.items()},
        'scope':'Verifier of a supplied Actions checker artifact. Site receipt intake and canonical merge are separate events.',
    }
    # Provenance may be enriched on a later invocation after Actions reports an upload digest.
    report_name='audit-provider-digest.json' if upload_sha else 'audit-local-digest.json'
    record(out/report_name,(json.dumps(report,indent=2)+'\n').encode())
    print(json.dumps({'verified':not failures,'report':str(out/report_name),'zip_sha256':archive_sha,'failures':failures}))
    return 0 if not failures else 1

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('zip',type=Path,help='Original ZIP bytes downloaded from GitHub Actions')
    ap.add_argument('--actions-digest',help='Published Actions SHA-256 of the ZIP, optionally prefixed by sha256:')
    ap.add_argument('--digest-source',help='Location of the provider-reported digest, such as the upload-artifact job log')
    ap.add_argument('--run-url')
    ap.add_argument('--job-url')
    ap.add_argument('--artifact-url')
    ap.add_argument('--out',type=Path,help='Output directory; default uses the ZIP digest')
    try:
        return audit(ap.parse_args())
    except (OSError,ValueError,zipfile.BadZipFile) as exc:
        print(f'Audit could not complete: {exc}',file=sys.stderr)
        return 2
if __name__=='__main__':
    sys.exit(main())
