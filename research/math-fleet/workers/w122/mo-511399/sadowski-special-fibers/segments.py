"""Read compacted completed rows plus the current append-only tail."""
from pathlib import Path
import gzip,json

def rows(path):
    archive=Path(str(path)+'.prefix.gz')
    if archive.exists():
        with gzip.open(archive,'rt') as source:
            for line in source:yield json.loads(line)
    if path.exists():
        with path.open() as source:
            for line in source:
                if line.endswith('\n'):yield json.loads(line)

def compact(path):
    archive=Path(str(path)+'.prefix.gz')
    if not path.exists() or not path.stat().st_size:return
    b=path.read_bytes();end=b.rfind(b'\n')+1
    tail=b[end:]
    if tail:
        try:json.loads(tail)
        except (json.JSONDecodeError,UnicodeDecodeError):pass
        else:b+=b'\n';end=len(b)
    body=b[:end]
    for line in body.splitlines():json.loads(line)
    old=archive.read_bytes() if archive.exists() else b''
    new=old+gzip.compress(body,mtime=0);temp=Path(str(archive)+'.tmp');temp.write_bytes(new)
    assert gzip.decompress(temp.read_bytes())==(gzip.decompress(old) if old else b'')+body
    temp.replace(archive);path.write_bytes(b'')


def rank_rows(root,shard):
    """Read the initial recorded descent and its optional compressed tail."""
    import base64
    path=root/f'wide-ranks-{shard}-of-8.jsonl'
    yield from rows(path)
    extra=root/f'wide-rank-extra-{shard}.json.gz.b64'
    if extra.is_file():
        yield from json.loads(gzip.decompress(base64.b64decode(extra.read_bytes())))
