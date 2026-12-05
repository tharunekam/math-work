"""Create the publisher's five-file receipt from a verified primary Actions archive."""
import argparse
from hashlib import sha256
import io
import json
from pathlib import Path, PurePosixPath
import re
import runpy
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
VALIDATOR = runpy.run_path(str(HERE / 'validate_results.py'))
LABELS = VALIDATOR['LABELS']


def create(archive, artifact_id, expected_digest, workflow, run_id, attempt, job_id):
    data = archive.read_bytes()
    if sha256(data).hexdigest() != expected_digest or not re.fullmatch('[0-9a-f]{64}', expected_digest):
        raise ValueError('Downloaded archive does not match the GitHub artifact digest')
    if min(artifact_id, job_id, run_id, attempt) <= 0:
        raise ValueError('Expected positive Actions identifiers')
    with tempfile.TemporaryDirectory(dir=archive.parent) as rawdir, zipfile.ZipFile(io.BytesIO(data)) as z:
        root = Path(rawdir)
        names = set()
        for member in z.infolist():
            path = PurePosixPath(member.filename)
            if (path.is_absolute() or '..' in path.parts or not path.parts or '\\' in member.filename
                    or member.filename in names or member.external_attr >> 28 == 10):
                raise ValueError(f'Invalid member {member.filename!r}')
            names.add(member.filename)
            if member.is_dir():
                continue
            out = root / path
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(z.read(member))
        check = VALIDATOR['validate'](root, workflow, run_id, attempt)
        spec = json.loads((HERE / 'manifest.json').read_bytes())
        binding = json.loads((HERE / 'binding.json').read_bytes())
        native = json.loads((HERE / 'native-smoke.json').read_bytes())
        items = []
        for label in LABELS:
            row = spec['items'][label]
            src = root / label
            raw = json.loads((src / 'receipt.json').read_bytes())
            verdict_bytes = (src / 'verdict.json').read_bytes()
            items.append(dict(label=label, exact_target=row['target'], source_blob=row['blob'],
                              source_bytes=row['bytes'], source_sha256=row['sha256'],
                              raw_verdict_sha256=sha256(verdict_bytes).hexdigest(),
                              raw_verdict=json.loads(verdict_bytes), exit_code=raw['exit_code'],
                              stdout=(src/'stdout.log').read_text(), stderr=(src/'stderr.log').read_text(),
                              check_log=(src/'check.log').read_text(), command=raw['command'],
                              axioms=check['files'][label]['axioms'], member_sha256=raw['raw_sha256']))
        return dict(result='All five files accepted by the unchanged stock checker on the new sole parent.',
                    fork_repository='tharunekam/open-math-agents', fork_branch=binding['ref'].removeprefix('refs/heads/'),
                    fork_head=check['head'], sole_parent_and_checker_commit=check['base'], fork_tree=native['tree'],
                    workflow_commit=workflow, workflow_run=run_id, run_attempt=attempt, job_id=job_id,
                    workflow_url=f'https://github.com/tharunekam/math-work/actions/runs/{run_id}',
                    job_url=f'https://github.com/tharunekam/math-work/actions/runs/{run_id}/job/{job_id}',
                    artifact_id=artifact_id, artifact_sha256=expected_digest, artifact_bytes=len(data),
                    artifact_filename=archive.name, formal_conjectures_commit=spec['formal_conjectures'],
                    mathlib_commit=spec['mathlib'], lean=VALIDATOR['EXPECTED_LEAN'], files=items)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--artifact-id', type=int, required=True)
    parser.add_argument('--sha256', required=True)
    parser.add_argument('--workflow', required=True)
    parser.add_argument('--run', type=int, required=True)
    parser.add_argument('--attempt', type=int, required=True)
    parser.add_argument('--job', type=int, required=True)
    args = parser.parse_args()
    print(json.dumps(create(args.archive, args.artifact_id, args.sha256, args.workflow,
                            args.run, args.attempt, args.job), indent=2, ensure_ascii=False))
