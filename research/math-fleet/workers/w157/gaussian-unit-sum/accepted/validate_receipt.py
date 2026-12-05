"""Validate exact proof, official result and checker inputs for the Gaussian siblings."""
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
import argparse,json,subprocess,zipfile


def digest(data):return sha256(data).hexdigest()


def validate(archive,expected,worker,source,official,run,artifact_id,dest):
    local=root/expected['folder']
    proof=(local/'Proof.lean').read_bytes()
    initial=json.loads((local/'lint.json').read_bytes())
    source_sha=expected['sha256']
    assert digest(proof)==source_sha
    comp=Path(archive).read_bytes();assert digest(comp)==official.removeprefix('sha256:')
    with zipfile.ZipFile(archive) as z:
        assert all('/' not in n and '..' not in n for n in z.namelist())
        assert len(z.namelist())==len(set(z.namelist()))
        data={n:z.read(n) for n in z.namelist()}
    verdict=json.loads(data['verdict.json'])
    assert verdict['ok'] is True and not verdict['errors'] and verdict['verdict']=='accepted',verdict
    assert verdict['reason']=='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
    assert all(initial[k]==verdict[k] for k in ['file','target','problem','type','prerequisite','polarity','theorem','imports'])
    assert data['source.sha256'].decode().split()==[source_sha,initial['file']]
    assert data['work-commit.txt'].decode().strip()==worker
    checker=data['checker-commit.txt'].decode().strip();mathlib=data['mathlib-commit.txt'].decode().strip()
    assert len(checker)==len(mathlib)==40 and all(c in '0123456789abcdef' for c in checker+mathlib)
    assert data['lean-version.txt'].decode().strip() and 'check.log' in data
    assert 'OMA_AUDIT_' in verdict['log'] and "'OMA.solution' depends on axioms" in verdict['log']
    assert 'sorryAx' not in verdict['log']
    original=(local/'check'/initial['prerequisite']).read_bytes()
    assert data['reduction.sha256'].decode().split()==[digest(original),'canonical/'+initial['prerequisite']]
    assert subprocess.check_output(['git','hash-object','--stdin'],input=original).decode().strip()=='00c89bc858be811f334353c4c4a95680d352f633'
    dest.mkdir(exist_ok=True,parents=True)
    for n,bs in data.items():(dest/n).write_bytes(bs)
    record=dict(target=initial['problem'],path=initial['file'],proof_sha256=source_sha,
      raw_verdict_sha256=digest(data['verdict.json']),original_source_commit=source,checked_worker_commit=worker,
      checker_commit=checker,mathlib_commit=mathlib,lean_version=data['lean-version.txt'].decode().strip(),
      prerequisite=initial['prerequisite'],source_git_blob=subprocess.check_output(['git','hash-object','--stdin'],input=proof).decode().strip(),
      archive_sha256=digest(comp),artifact_id=artifact_id,run=f'https://github.com/tharunekam/math-work/actions/runs/{run}',
      verified_at=datetime.now(timezone.utc).isoformat())
    (dest/'provenance.json').write_text(json.dumps(record,indent=2)+'\n');return record

root=Path(__file__).resolve().parent.parent
settings={'w157':dict(folder='gaussian-unit-sum',sha256='455bdb68573a610cf0dcbca53df9d902c40e7d0eacc7559217b1f8141588f165'),
'w161':dict(folder='gaussian-product',sha256='d254cb670ae3ccdc03d990a420065d799205094dd25438b3130efe724f2b1d49')}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('lane',choices=settings);p.add_argument('zip');p.add_argument('checked_revision');p.add_argument('original_revision');p.add_argument('official_digest');p.add_argument('run_id',type=int);p.add_argument('artifact_id',type=int);p.add_argument('dest',type=Path);a=p.parse_args()
    print(json.dumps(validate(a.zip,settings[a.lane],a.checked_revision,a.original_revision,a.official_digest,a.run_id,a.artifact_id,a.dest),indent=2))
