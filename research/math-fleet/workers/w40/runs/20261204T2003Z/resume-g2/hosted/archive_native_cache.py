"""Authenticate the original Lake artifact and materialize exact cache and receipt bytes."""
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile
import zipfile

RUN = 47452109595
JOB = 145456256246
ARTIFACT = 15902734795
HEAD = 'fe3bce30ccedd3ee25eb094c77c76cdfb9db8824'
ZIP_SHA = 'e982e07de2088c94ec381464a3599d80779acc5fe3e9802d66a72a61d0586d4a'
TAR_SHA = '4f8a7700a1c42509441dc7a3468edf9b6de2a712858d14217487a60328e7f484'
MODULE = 'OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1'
FILES = ('lake-through-5.tar.gz', 'lake-through-5-files.json', 'lake-through-5.json',
         'lake-no-build-recheck.json', 'stage-provenance.json')
CHECKER = Path(__file__).resolve().parent.parent.parent / 'checker'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    archive, info, job_path, destination = map(Path, sys.argv[1:])
    a = json.loads(info.read_bytes())
    job = json.loads(job_path.read_bytes())
    if not (a['id'] == ARTIFACT and a['name'] == 'w40-native-final-' + HEAD and not a['expired']
            and a['workflow_run']['id'] == RUN and a['workflow_run']['head_sha'] == HEAD
            and a['workflow_run']['head_branch'] == 'research/math-fleet/w40'
            and a['digest'] == 'sha256:' + ZIP_SHA and a['size_in_bytes'] == archive.stat().st_size
            and digest(archive.read_bytes()) == ZIP_SHA and job['id'] == JOB and job['run_id'] == RUN
            and job['name'] == 'prerequisites' and job['status'] == 'completed' and job['conclusion'] == 'success'):
        raise ValueError('Incorrect artifact, source branch, job conclusion or ZIP checksum')
    with zipfile.ZipFile(archive) as z:
        files = {name: z.read(name) for name in FILES}
    stage = json.loads(files['stage-provenance.json'])
    expected = {'formal_conjectures': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                'mathlib': '0df444a360eaa60ab8c11dca51a86af692955474',
                'upstream': 'f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd',
                'upstream_checker_sha256': '28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf'}
    if any(stage[key] != value for key, value in expected.items()):
        raise ValueError('Unexpected upstream, checker or dependency version')
    original = json.loads((CHECKER / 'formal-source-provenance.json').read_bytes())
    inputs = {original['path']: (original['git_blob'], CHECKER / 'inputs/runtime' / original['path'])}
    for row in json.loads((CHECKER / 'canonical-prerequisites.json').read_bytes())['prerequisites']:
        name = 'OMAReductions/R_' + Path(row['path']).stem.replace('.', '_') + '.lean'
        inputs[name] = (row['git_blob'], CHECKER / 'inputs' / row['path'])
    manifest = json.loads(files['lake-through-5-files.json'])
    raw = files['lake-through-5.tar.gz']
    if manifest['sha256'] != TAR_SHA or digest(raw) != TAR_SHA or len(manifest['members']) != 287:
        raise ValueError('Incorrect native cache tar or manifest')
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:gz') as t:
        if sorted(t.getnames()) != sorted(manifest['members']):
            raise ValueError('Native member names differ from the manifest')
        for row in t:
            if not row.isfile() or digest(t.extractfile(row).read()) != manifest['members'][row.name]:
                raise ValueError('Changed native product: ' + row.name)
    if set(stage['source_files']) != set(inputs):
        raise ValueError('Wrong canonical source closure')
    for name, (blob, file) in inputs.items():
        data = file.read_bytes()
        source_blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        if (source_blob != blob or stage['source_files'][name] != {'git_blob': blob, 'sha256': digest(data)}
                or manifest['members'][name] != digest(data)):
            raise ValueError('Unexpected original source: ' + name)
    for name, command in [('lake-through-5.json', ['lake', 'build', MODULE]),
                          ('lake-no-build-recheck.json', ['lake', '--no-build', 'build', MODULE])]:
        receipt = json.loads(files[name])
        if receipt['command'] != command or receipt['exit_code'] != 0:
            raise ValueError('Native Lake verification did not pass')
    receipt = {'repository': 'tharunekam/math-work', 'worker_branch': 'research/math-fleet/w40',
               'source_commit': HEAD, 'run_id': RUN, 'job_id': JOB, 'artifact_id': ARTIFACT,
               'artifact_name': a['name'], 'zip_sha256': ZIP_SHA, 'zip_bytes': archive.stat().st_size,
               'native_tar_sha256': TAR_SHA, 'native_members': len(manifest['members']),
               'files': {name: digest(data) for name, data in files.items()}}
    files['archive-origin.json'] = (json.dumps(receipt, indent=2) + '\n').encode()
    destination.mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        (destination / name).write_bytes(data)
    print('Verified original native archive and both successful Lake checks:', TAR_SHA)


if __name__ == '__main__':
    main()
