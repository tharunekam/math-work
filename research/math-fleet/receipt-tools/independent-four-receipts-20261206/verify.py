"""Independent SSHSIG verification of original artifact 15984121616.
Usage: python3 verify.py path/to/original.zip
No network, no signing, no trust in the hosted verifier's conclusions.
"""
import base64, hashlib, json, struct, sys, time, zipfile
from pathlib import Path
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import padding
from cryptography.exceptions import InvalidSignature


def digest(b):
    return hashlib.sha256(b).hexdigest()


def ssh_string(b):
    return struct.pack('>I', len(b)) + b


def take(b):
    assert len(b) >= 4
    n, = struct.unpack('>I', b[:4])
    assert n <= len(b)-4
    return b[4:4+n], b[4+n:]


def verify(manifest, signature, keyblob):
    lines = signature.splitlines()
    assert lines[0] == b'-----BEGIN SSH SIGNATURE-----'
    assert lines[-1] == b'-----END SSH SIGNATURE-----'
    blob = base64.b64decode(b''.join(lines[1:-1]), validate=True)
    assert blob[:10] == b'SSHSIG\x00\x00\x00\x01'
    key, rest = take(blob[10:])
    namespace, rest = take(rest)
    reserved, rest = take(rest)
    hashname, rest = take(rest)
    sigblob, rest = take(rest)
    assert not rest and key == keyblob
    assert namespace == b'lefttosolve-submit' and not reserved and hashname == b'sha512'
    alg, rest = take(sigblob)
    sig, rest = take(rest)
    assert alg == b'rsa-sha2-512' and not rest
    message = b'SSHSIG' + b''.join(map(ssh_string, (namespace, reserved, hashname, hashlib.sha512(manifest).digest())))
    public = serialization.load_ssh_public_key(b'ssh-rsa ' + base64.b64encode(key))
    public.verify(sig, message, padding.PKCS1v15(), hashes.SHA512())


def main():
    start = time.perf_counter()
    original = Path(sys.argv[1]).read_bytes()
    assert len(original) == 18324
    assert digest(original) == '0ae2a6ff1d887254ce1711fb7ef6a02f8b4475d5c6d0bb413dc39727b8d5cbcb'
    with zipfile.ZipFile(sys.argv[1]) as z:
        assert z.testzip() is None and len(set(z.namelist())) == len(z.namelist()) == 20
        files = {name: z.read(name) for name in z.namelist()}
    host = json.loads(files['audit.json'])
    for row in host['observations']:
        assert row['status'] == 200 and len(files[row['name']]) == row['bytes']
        assert digest(files[row['name']]) == row['sha256']
    keyline = files['allowed_signers'].split()
    assert keyline[0:2] == [b'tharunekam', b'ssh-rsa']
    key = base64.b64decode(keyline[2], validate=True)
    assert keyline[2] in [line.split()[1] for line in files['github-public-keys.txt'].splitlines()]
    fingerprint = base64.b64encode(hashlib.sha256(key).digest()).decode().rstrip('=')
    assert fingerprint == 'BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc'
    queue = json.loads(files['all-author-queue.json'])
    assert queue['enabled'] and queue['live']
    records = []
    signed_rows = []
    internal_links = 0
    for seq in (45971, 46813, 46951, 47151):
        receipt = json.loads(files[f'receipt-{seq}.json'])
        envelope = json.loads(files[f'submission-{seq}.json'])
        manifest = files[f'manifest-{seq}.txt']
        signature = files[f'signature-{seq}.txt']
        assert manifest == envelope['manifest'].encode() and signature == envelope['signature'].encode()
        verify(manifest, signature, key)
        try:
            verify(manifest + b'\n', signature, key)
        except InvalidSignature:
            pass
        else:
            raise AssertionError('tampered manifest accepted')
        assert envelope['handle'] == receipt['handle'] == 'tharunekam'
        lines = [line.split() for line in manifest.decode().splitlines() if line.startswith('file ')]
        entries = {p: (g,h) for _,p,g,h in lines}
        assert len(entries) == len(lines)
        prev = None
        assert len(envelope['receipts']) == len(entries) == envelope['accepted']
        for rr in sorted(envelope['receipts'], key=lambda r: r['seq']):
            assert rr['handle'] == envelope['handle'] and rr['submission'] == envelope['id']
            assert entries[rr['path']] == (rr['gitBlob'], rr['sha256'])
            assert digest(base64.b64decode(b''.join(signature.splitlines()[1:-1]))) == rr['sigDigest']
            line = 'r1 ' + ' '.join(str(rr[k]) for k in ['seq','receivedAt','handle','path','gitBlob','sha256','submission','sigDigest','prevHash'])
            assert digest(line.encode()) == rr['entryHash']
            if prev is not None:
                assert rr['seq'] == prev['seq'] + 1 and rr['prevHash'] == prev['entryHash']
                internal_links += 1
            prev = rr
            signed_rows.append({k:rr[k] for k in ['seq','path','gitBlob','sha256','entryHash','state']})
        inner = next(r for r in envelope['receipts'] if r['seq'] == seq)
        assert inner['path'] == receipt['path'] and receipt['seq'] == seq
        assert inner['submission'] == envelope['id'] and receipt['submission'] == '/api/submissions/' + envelope['id']
        assert digest(receipt['line'].encode()) == inner['entryHash'] == receipt['entryHash']
        assert digest(base64.b64decode(b''.join(signature.splitlines()[1:-1]))) == inner['sigDigest']
        assert entries[receipt['path']] == (inner['gitBlob'], inner['sha256'])
        assert queue['earliest'][receipt['path']] == {k: inner[k] for k in ['seq','handle','receivedAt']}
        assert receipt['state'] == inner['state'] == 'queued'
        records.append({'seq':seq,'path':receipt['path'],'git_blob':inner['gitBlob'],'source_sha256':inner['sha256'],'state_at_observation':receipt['state'],'signed_files':len(entries),'manifest_sha256':digest(manifest),'signature_binary_sha256':inner['sigDigest'],'signature_armor_sha256':digest(signature),'tamper_rejected':True})
    print(json.dumps({'archive_sha256':digest(original),'archive_members':len(files),'observation_hashes_verified':len(host['observations']),'public_key_fingerprint':'SHA256:'+fingerprint,'earliest_observed_at':host['observations'][1]['finished_at'],'verified':records,'signed_rows':signed_rows,'internal_links':internal_links,'elapsed_seconds':time.perf_counter()-start},indent=2))

if __name__ == '__main__':
    main()
