#!/usr/bin/env python3
"""Archive local ZIP bytes from a specific GitHub Actions run. Authenticate the ZIP
against the externally supplied artifact digest and the source packet against its
separately supplied hash. Do not overwrite a previous archive or report. The
caller obtains run, job, artifact, and immutable commit identifiers from GitHub.
A successful ingestion is not a successful compilation or root verification."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import tempfile
import zipfile

from replay_exploratory_receipt import replay


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def ingest(archive, destination, run_id, job_id, artifact_id, head, archive_digest, request_digest):
    require(re.fullmatch('[a-f0-9]{40}', head), 'bad workflow head')
    require(all(re.fullmatch('[a-f0-9]{64}', h) for h in (archive_digest, request_digest)), 'bad SHA-256')
    require(all(isinstance(v, int) and v > 0 for v in (run_id, job_id, artifact_id)), 'bad run identification')
    require(archive.stat().st_size <= 8_000_000, 'unexpected archive size')
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == archive_digest, 'ZIP digest mismatch')
    require(not destination.exists(), 'receipt destination already exists')
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.ingest-', dir=destination.parent) as tmp:
        stage=Path(tmp)/'receipt'; stage.mkdir(); names=set(); total=0
        with zipfile.ZipFile(archive) as z:
            members=z.infolist(); require(len(members)<=300, 'too many archive members')
            for m in members:
                path=PurePosixPath(m.filename)
                require(not path.is_absolute() and '..' not in path.parts and '\\' not in m.filename and path.parts, 'non-relative archive path')
                require(str(path)==m.filename.rstrip('/'), 'noncanonical archive path')
                require(not stat.S_ISLNK(m.external_attr >> 16), 'archive symlink')
                if m.is_dir(): continue
                require(str(path) not in names, 'duplicate archive member'); names.add(str(path))
                total+=m.file_size
                require(m.file_size<=2_000_000 and total<=16_000_000, 'unexpected expanded archive size')
                target=stage/path; target.parent.mkdir(exist_ok=True,parents=True)
                with target.open('xb') as stream: stream.write(z.read(m))
        rows=(stage/'SHA256SUMS').read_text().splitlines()
        require(names=={'SHA256SUMS'}|{row.split('  ',1)[1] for row in rows}, 'archive member set differs from SHA256SUMS')
        result=replay(stage,run_id,head,request_digest)
        def sidecar(name,payload):
            with (stage/name).open('x') as out: out.write(json.dumps(payload,indent=2)+'\n')
        provenance=dict(repository='tharunekam/math-work',run_id=run_id,job_id=job_id,artifact_id=artifact_id,head_sha=head,artifact_zip_sha256=archive_digest,checksums_verified=result['verified_raw_checksums'],verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),official_checked=False)
        errors=[]
        for i,s in enumerate(result['sources']):
            for line in (stage/f'explore-{i}.stdout.log').read_text().splitlines():
                x=json.loads(line)
                if x.get('severity')=='error': errors.append(dict(source=s['path'],line=x['pos']['line'],column=x['pos']['column'],message=x['data']))
        sidecar('artifact-provenance.json',provenance); sidecar('root-location-audit-replay.json',result); sidecar('compile-errors.json',errors)
        require(not destination.exists(), 'receipt destination created by another process')
        os.rename(stage, destination)
    return {k:v for k,v in result.items() if k!='location_audits'}


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('archive',type=Path);ap.add_argument('destination',type=Path)
    for name in ('run-id','job-id','artifact-id'): ap.add_argument('--'+name,type=int,required=True)
    for name in ('head','archive-digest','request-digest'): ap.add_argument('--'+name,required=True)
    a=ap.parse_args()
    print(json.dumps(ingest(a.archive,a.destination,a.run_id,a.job_id,a.artifact_id,a.head,a.archive_digest,a.request_digest),indent=2))
