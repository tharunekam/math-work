"""Verify a Left to Solve receipt against the archived proof and GitHub signer."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import urlencode


SITE = 'https://www.lefttosolve.com'
SIGNER = 'tharunekam'
NAMESPACE = 'lefttosolve-submit'


def fetch(url):
    return subprocess.run(['curl', '--fail', '--silent', '--show-error', '--location',
                           '--max-time', '25', url], capture_output=True, check=True).stdout


def require(value, message):
    if not value:
        raise ValueError(message)


def verify(row, raw_receipt, raw_submission, public_keys):
    receipt = json.loads(raw_receipt)
    submission = json.loads(raw_submission)
    link = re.fullmatch(r'/api/submissions/([0-9a-f]{24})', receipt['submission'])
    require(link and link[1] == submission['id'], 'inconsistent public submission identifier')
    require(receipt['handle'] == submission['handle'] == SIGNER, 'unexpected signer')
    require(receipt['path'] == row['path'], 'receipt path differs from checked proof')
    sequence = receipt['seq']
    require(type(sequence) is int and sequence > 0, 'invalid sequence')
    matches = [r for r in submission['receipts'] if r['seq'] == sequence]
    require(len(matches) == 1, 'receipt omitted or duplicated in submission')
    entry = matches[0]
    require([entry[k] for k in ('path', 'gitBlob', 'sha256', 'handle', 'submission')] ==
            [row['path'], row['blob'], row['sha256'], SIGNER, link[1]], 'incorrect signed source')
    require(entry['receivedAt'] == receipt['receivedAt'] and entry['entryHash'] == receipt['entryHash'],
            'receipt journal entry differs from submission')
    fields = ['r1', str(sequence), entry['receivedAt'], SIGNER, row['path'], row['blob'],
              row['sha256'], link[1], entry['sigDigest'], entry['prevHash']]
    require(receipt['line'] == ' '.join(fields), 'journal fields differ')
    require(receipt['entryHash'] in {sha256((receipt['line'] + end).encode()).hexdigest()
                                     for end in ('', '\n')}, 'journal entry hash differs')
    manifest = submission['manifest']
    require(manifest.splitlines().count('file {path} {blob} {sha256}'.format(**row)) == 1
            and manifest.splitlines().count('handle ' + SIGNER) == 1, 'manifest does not bind the proof')
    armor = submission['signature'].splitlines()
    require(armor[0] == '-----BEGIN SSH SIGNATURE-----' and armor[-1] == '-----END SSH SIGNATURE-----',
            'invalid SSH signature armor')
    signature = base64.b64decode(''.join(armor[1:-1]), validate=True)
    require(sha256(signature).hexdigest() == entry['sigDigest'], 'journal signature hash differs')
    with tempfile.TemporaryDirectory() as folder:
        allowed = Path(folder) / 'allowed_signers'
        sig = Path(folder) / 'signature'
        keys = [line.split()[:2] for line in public_keys.decode().splitlines() if line.strip()]
        require(keys and all(len(k) == 2 for k in keys), 'no registered SSH keys')
        allowed.write_text(''.join(f'{SIGNER} {kind} {data}\n' for kind, data in keys))
        sig.write_text(submission['signature'])
        result = subprocess.run(['ssh-keygen', '-Y', 'verify', '-f', str(allowed), '-I', SIGNER,
                                 '-n', NAMESPACE, '-s', str(sig)], input=manifest.encode(),
                                capture_output=True, check=True)
    return {'status':'SUBMITTED', 'sequence':sequence, 'received_at':entry['receivedAt'],
            'path':row['path'], 'proof_sha256':row['sha256'], 'git_blob':row['blob'],
            'url':SITE + '/r/' + str(sequence), 'submission_url':SITE + receipt['submission'],
            'registry_submission_url':'https://lefttosolve.com' + receipt['submission'],
            'receipt_state':receipt['state'], 'entry_hash':entry['entryHash'],
            'receipt_sha256':sha256(raw_receipt).hexdigest(),
            'submission_sha256':sha256(raw_submission).hexdigest(),
            'signature_namespace':NAMESPACE, 'key_register':'https://github.com/' + SIGNER + '.keys',
            'signature_verification':(result.stdout + result.stderr).decode().strip()}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('publication', type=Path)
    folder = p.parse_args().publication
    intake = json.loads((folder / 'publisher-intake.json').read_bytes())
    row = intake['record']
    query = urlencode({'view':'earliest', 'paths':row['path']})
    current = json.loads(fetch(SITE + '/api/queue?' + query))
    require(current['live'] is True and set(current['earliest']) <= {row['path']}, 'unavailable priority')
    match = current['earliest'].get(row['path'])
    if match is None:
        print('No signed receipt for the exact path.')
        return
    require(match['handle'] == SIGNER and type(match['seq']) is int and match['seq'] > 0,
            'another signer has publication priority')
    receipt = fetch(SITE + '/r/' + str(match['seq']))
    rel = json.loads(receipt)['submission']
    require(re.fullmatch(r'/api/submissions/[0-9a-f]{24}', rel), 'invalid public receipt URL')
    submission = fetch(SITE + rel)
    result = verify(row, receipt, submission, fetch('https://github.com/' + SIGNER + '.keys'))
    require(result['sequence'] == match['seq'] and result['received_at'] == match['receivedAt'],
            'priority and authenticated receipt differ')
    result.update(central_intake=intake['intake_commit'], clean_stock_run=intake['stock_check'])
    (folder / f"receipt-{result['sequence']}.json").write_bytes(receipt)
    (folder / 'signed-submission.json').write_bytes(submission)
    (folder / 'SUBMITTED.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
