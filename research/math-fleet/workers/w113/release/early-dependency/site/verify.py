"""Verify the original signed manifest, all six hash-chain entries, and the exact W113 source."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

SEQ = 38154
SUBMISSION = 'bc99e72730dad4652fd1141d'
PATH = 'reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1.lean'
FORK = '6ebe27797618dc81873f5510f80019211833218c'

def verify(filing, public, public_keys, source):
    assert filing['id'] == SUBMISSION and filing['handle'] == 'tharunekam'
    assert public['seq'] == SEQ and public['submission'] == '/api/submissions/' + SUBMISSION
    signature = filing['signature']
    digest = hashlib.sha256(base64.b64decode(''.join(signature.splitlines()[1:-1]), validate=True)).hexdigest()
    keys = public_keys.splitlines()
    assert keys and all(k.startswith(('ssh-', 'ecdsa-', 'sk-')) for k in keys)
    with tempfile.TemporaryDirectory() as directory:
        allow, sig = (Path(directory)/n for n in ['allowed', 'signature'])
        allow.write_text(''.join('tharunekam '+key+'\n' for key in keys))
        sig.write_text(signature)
        result = subprocess.run(['ssh-keygen','-Y','verify','-f',str(allow),'-I','tharunekam','-n','lefttosolve-submit','-s',str(sig)],
                                input=filing['manifest'].encode(), capture_output=True, check=True)
    rows = filing['receipts']
    manifest = {line[1]:line[2:] for line in map(str.split,filing['manifest'].splitlines()) if line[:1] == ['file'] and len(line)==4}
    assert len(rows)==len(manifest)==filing['accepted']==6 and {r['path'] for r in rows}==set(manifest)
    assert all(b['seq']==a['seq']+1 and a['entryHash']==b['prevHash'] for a,b in zip(rows,rows[1:]))
    for r in rows:
        assert r['sigDigest']==digest and r['handle']=='tharunekam' and r['submission']==SUBMISSION
        assert [r['gitBlob'],r['sha256']]==manifest[r['path']]
        line=' '.join(str(x) for x in ['r1',r['seq'],r['receivedAt'],r['handle'],r['path'],r['gitBlob'],r['sha256'],r['submission'],r['sigDigest'],r['prevHash']])
        assert hashlib.sha256(line.encode()).hexdigest()==r['entryHash']
        if r['seq']==SEQ:
            assert r['path']==PATH and public['line']==line and public['entryHash']==r['entryHash']
    target=next(r for r in rows if r['seq']==SEQ)
    assert hashlib.sha1(f'blob {len(source)}\0'.encode()+source).hexdigest()==target['gitBlob']=='5faaf8931f07309f938fdb2b4502770e2bfb41fe'
    assert hashlib.sha256(source).hexdigest()==target['sha256']=='cf381178b133020fdce0be5f525184378f48ab8f4d56b0824d93d2d967b299ab'
    return {'status':'SUBMITTED','scope':'W113 part 001 four-way reduction for the pentagon-light Vega13 case','fork_head':FORK,
            'received_at':target['receivedAt'],'receipt':SEQ,'receipt_url':'https://lefttosolve.com/r/'+str(SEQ),'submission':SUBMISSION,
            'receipt_state':public['state'],'submission_state':filing['state'],'source_path':PATH,'source_bytes':len(source),
            'source_sha256':target['sha256'],'git_blob':target['gitBlob'],'manifest_sha256':hashlib.sha256(filing['manifest'].encode()).hexdigest(),
            'signature_digest':digest,'github_key_verification':result.stdout.decode().strip(),'chain_entries_verified':[r['seq'] for r in rows],
            'proof_checker_run':47511778527,'upstream_merge':None,'leaderboard_credit':None}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('filing','receipt','keys','source'):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(json.loads(args.filing.read_bytes()),json.loads(args.receipt.read_bytes()),args.keys.read_text(),args.source.read_bytes()),indent=2))
