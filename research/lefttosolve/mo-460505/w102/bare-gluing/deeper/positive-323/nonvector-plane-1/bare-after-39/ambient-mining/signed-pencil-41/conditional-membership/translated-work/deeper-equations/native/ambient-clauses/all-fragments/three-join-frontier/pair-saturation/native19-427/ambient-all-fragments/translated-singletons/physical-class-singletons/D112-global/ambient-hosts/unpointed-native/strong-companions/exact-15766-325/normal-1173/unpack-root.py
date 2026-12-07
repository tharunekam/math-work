"""Check chunk SHA-256s and write the byte-exact full proof and its ordered original journal."""
import base64,hashlib,json,sys,zlib
from pathlib import Path
p=Path(sys.argv[1]).resolve();manifest=json.loads((p/'proof.json').read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def verified(b,s):
    if sha(b)!=s:raise ValueError('SHA-256 mismatch')
    return b
compressed=b''.join(verified(base64.b64decode((p/Path(piece['path']).name).read_bytes()),piece['sha256']) for piece in manifest['pieces'])
raw=verified(zlib.decompress(verified(compressed,manifest['zlib_sha256'])),manifest['raw_sha256'])
assert len(raw)==manifest['size']
journal=json.loads(verified(zlib.decompress(base64.b64decode(manifest['packet_journal_zlib_base64'])),manifest['packet_journal_raw_sha256']))
assert len(journal)==manifest['total_packets']
(p/'full.bin').write_bytes(raw)
(p/'completed-packets.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in journal))
print(manifest['original_id'],len(raw),len(journal),sha(raw))
