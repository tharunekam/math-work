"""Replay the archived public receipt and clean checker evidence using Python and OpenSSH."""
import base64
import hashlib
import json
import re
import subprocess
import tempfile
import zipfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()


def require(condition, label):
    if not condition:
        raise ValueError(label)


def main():
    status = json.loads((ROOT/'status.json').read_bytes())
    proof = status['source']
    archive = ROOT/'clean-check-47516477222.zip'
    require(sha(archive.read_bytes()) == 'ea6534d70e3daad723cafe523fe9f899a56f81ce310a69c834383f4348296c4e', 'clean ZIP')
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == 13 == len(set(names)), 'ZIP entry inventory')
        expected = {name: sha(z.read(name)) for name in names if name != 'SHA256SUMS'}
        recorded = {path.removeprefix('./'): digest for digest,path in (line.split('  ',1) for line in z.read('SHA256SUMS').decode().splitlines())}
        require(recorded == expected, 'ZIP payload hashes')
        raw = z.read('verdict.json')
        require(sha(raw) == 'cfef55e445033854b49c68ad66779f67055bf0e41ed43a393ae96f74c46c6ebe', 'raw verdict')
        verdict = json.loads(raw)
        require(z.read('lint.exit').strip() == z.read('checker.exit').strip() == b'0', 'process exits')
        require(verdict['verdict'] == 'accepted' and verdict['theorem'] == 'OMA.solution' and verdict['target'] == status['target'] and not verdict['errors'], 'kernel verdict')
        require("'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in verdict['log'] and len(verdict['log']) < 6000 and not re.search(r'\b(warning|error):', verdict['log']), 'complete axiom and diagnostic log')
        require(z.read('proof.sha256').decode().strip() == f"{proof['sha256']}  canonical/{verdict['file']}", 'archive source binding')
    sub = json.loads((ROOT/'submission-914a6df22d716fd3ecb22850.json').read_bytes())
    ledger = json.loads((ROOT/'receipts-38539-38543.json').read_bytes())['receipts']
    require([row['seq'] for row in ledger] == list(range(38539,38544)), 'receipt numbers')
    previous = None
    for row in ledger:
        require(sha(row['line'].encode()) == row['entryHash'], 'receipt hash')
        if previous:
            require(row['line'].split()[-1] == previous, 'chain link')
        previous = row['entryHash']
    require(sub['handle'] == 'tharunekam' and sub['state'] == 'live' and sub['id'] == '914a6df22d716fd3ecb22850', 'submission identity')
    require([r['seq'] for r in sub['receipts']] == [38540,38541,38542], 'submission inventory')
    sig = base64.b64decode(''.join(sub['signature'].splitlines()[1:-1]), validate=True)
    require(sig[:10] == b'SSHSIG\0\0\0\1', 'SSHSIG version')
    key_length = int.from_bytes(sig[10:14], 'big')
    pub = sig[14:14+key_length]
    fingerprint = base64.b64encode(hashlib.sha256(pub).digest()).decode().rstrip('=')
    require(fingerprint == 'BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc', 'public signer fingerprint')
    for row in sub['receipts']:
        require(row['sigDigest'] == sha(sig), 'signature digest')
        require(f"file {row['path']} {row['gitBlob']} {row['sha256']}" in sub['manifest'].splitlines(), 'manifest file binding')
        canonical_line = ' '.join(str(row[k]) for k in ['seq','receivedAt','handle','path','gitBlob','sha256','submission','sigDigest','prevHash'])
        require('r1 '+canonical_line == ledger[row['seq']-38539]['line'], 'signed receipt binding')
    h1 = sub['receipts'][0]
    require(h1['path'] == verdict['file'] and h1['gitBlob'] == proof['git_blob'] and h1['sha256'] == proof['sha256'], 'checked proof in signed submission')
    with tempfile.TemporaryDirectory() as temp_dir:
        tmp = Path(temp_dir)
        (tmp/'allowed').write_text('tharunekam ssh-rsa '+base64.b64encode(pub).decode()+'\n')
        (tmp/'sig').write_text(sub['signature'])
        subprocess.run(['ssh-keygen','-Y','verify','-f',str(tmp/'allowed'),'-I','tharunekam','-n','lefttosolve-submit','-s',str(tmp/'sig')],input=sub['manifest'].encode(),check=True)
    print('Verified all 12 ZIP payload hashes, the clean verdict and the signed three-file receipt.')


if __name__ == '__main__':
    main()
