"""Independently authenticate the public W110 site filing and its exact sources."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

EXPECTED = {
    'proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.lean': 36119,
    'proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.lean': 36120,
    'reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.lean': 36123,
}
FORK = 'ef410961f6459cfd6e96d432b01d75a29b86fe0a'

def verify(submission, public_keys, git_repo):
    filing = json.loads(Path(submission).read_bytes())
    assert filing['id'] == 'ee0d993dcf6b58b090e22c1d' and filing['handle'] == 'tharunekam'
    signature = filing['signature']
    digest = hashlib.sha256(base64.b64decode(''.join(signature.splitlines()[1:-1]), validate=True)).hexdigest()
    keys = Path(public_keys).read_text().splitlines()
    assert keys and all(line.startswith(('ssh-', 'ecdsa-', 'sk-')) for line in keys)
    with tempfile.TemporaryDirectory() as work:
        allowed = Path(work) / 'allowed'
        sig = Path(work) / 'sig'
        allowed.write_text(''.join('tharunekam '+k+'\n' for k in keys))
        sig.write_text(signature)
        p = subprocess.run(['ssh-keygen', '-Y', 'verify', '-f', str(allowed), '-I', 'tharunekam',
                            '-n', 'lefttosolve-submit', '-s', str(sig)], input=filing['manifest'].encode(),
                           capture_output=True, check=True)
    manifest = {item[1]: item[2:] for line in filing['manifest'].splitlines()
                if (item := line.split()) and item[0] == 'file' and len(item)==4}
    receipts = filing['receipts']
    assert {r['path'] for r in receipts} == set(manifest) and len(receipts) == len(manifest) == 6
    assert all(a['entryHash'] == b['prevHash'] and a['seq']+1==b['seq'] for a,b in zip(receipts,receipts[1:]))
    checked = []
    for row in receipts:
        path = row['path']
        assert row['sigDigest'] == digest and row['submission'] == filing['id']
        assert manifest[path] == [row['gitBlob'],row['sha256']]
        if path not in EXPECTED:
            continue
        raw = subprocess.check_output(['git','-C',str(git_repo),'show',FORK+':'+path])
        blob = hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()
        assert hashlib.sha256(raw).hexdigest()==row['sha256'] and blob==row['gitBlob']
        assert row['seq'] == EXPECTED[path]
        checked.append(path)
    assert set(checked) == set(EXPECTED)
    return {'verified_handle':filing['handle'],'signature_verification':p.stdout.decode().strip(),
            'manifest_sha256':hashlib.sha256(filing['manifest'].encode()).hexdigest(),
            'signature_digest':digest,'signed_files':len(manifest),'matched_w110_sources':checked,
            'fork':FORK,'received_at':filing['received_at'],'receipt_range':[receipts[0]['seq'],receipts[-1]['seq']]}

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('submission')
    parser.add_argument('github_public_keys')
    parser.add_argument('fork_checkout')
    args = parser.parse_args()
    print(json.dumps(verify(args.submission, args.github_public_keys, args.fork_checkout),indent=2))
