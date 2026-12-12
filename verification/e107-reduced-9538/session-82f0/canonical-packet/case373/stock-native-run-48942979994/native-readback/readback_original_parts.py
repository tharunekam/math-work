import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess

B = Path('/workspace/scratch/91ecf0fdc17d/proofscope-e107-82f0')
R = Path('/workspace/scratch/91ecf0fdc17d/recovery/session-82f0/e107-case373')
PREFIX = 'verification/e107-reduced-9538/session-82f0/canonical-packet/case373/stock-native-run-48942979994/original-artifact.parts'


def git(*args):
    return subprocess.check_output(['git', '-C', str(B), *args])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--commit', required=True)
    args = parser.parse_args()
    assert re.fullmatch(r'[a-f0-9]{40}', args.commit)
    assert git('rev-parse', 'FETCH_HEAD').decode().strip() == args.commit
    manifest_data = git('show', args.commit + ':' + PREFIX + '/manifest.json')
    assert manifest_data == (B / PREFIX / 'manifest.json').read_bytes()
    manifest = json.loads(manifest_data)
    assert manifest['session'] == 'sess-20261211-2255-82f0'
    assert manifest['run_id'] == 48942979994 and manifest['run_attempt'] == 1
    assert manifest['artifact_id'] == 16604233156
    assert len(manifest['parts']) == 5
    total = 0
    original_sha = hashlib.sha256()
    original_git = hashlib.sha1(b'blob ' + str(manifest['original']['bytes']).encode() + b'\0')
    checked = []
    for part in manifest['parts']:
        assert part['offset'] == total
        assert re.fullmatch(r'part-\d{3}\.bin', part['path'])
        rel = PREFIX + '/' + part['path']
        data = git('show', args.commit + ':' + rel)
        assert data == (B / rel).read_bytes()
        assert len(data) == part['bytes'] <= manifest['part_size_limit']
        assert hashlib.sha256(data).hexdigest() == part['sha256']
        assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == part['git_blob']
        original_sha.update(data)
        original_git.update(data)
        total += len(data)
        checked.append({**part, 'path': rel})
        print('native_original_part_verified', part['path'], len(data), flush=True)
    assert total == manifest['original']['bytes'] == 34721281
    assert original_sha.hexdigest() == manifest['original']['sha256'] == 'a9296336f9468f5eb08b094ffc8a7b44c95a9b407cffeefb01727d688ddc70ba'
    assert original_git.hexdigest() == manifest['original']['git_blob']
    receipt = {'session_id': 'sess-20261211-2255-82f0',
               'verified_at': datetime.now(timezone.utc).isoformat(),
               'commit': args.commit, 'run_id': manifest['run_id'],
               'artifact_id': manifest['artifact_id'],
               'native_complete_part_readback': True,
               'native_stream_reassembly_matches_original_zip': True,
               'original': manifest['original'], 'parts': checked,
               'compiled_objects_extracted': False, 'duplicate_zip_materialized': False}
    output = R / 'pass-archive-native-parts-readback.json'
    output.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'receipt': str(output), 'original': receipt['original'],
                      'parts': len(checked), 'commit': args.commit}), flush=True)


if __name__ == '__main__':
    main()
