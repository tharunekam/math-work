"""Recover three real physical decision trees from the hash-pinned native archive."""
from pathlib import Path
import hashlib, io, json, lzma, tarfile, sys
code=Path(sys.argv[1]); output=Path(sys.argv[2])
raw=b''.join(p.read_bytes() for p in sorted((code/'all-native-7256').glob('part-*')))
assert hashlib.sha256(raw).hexdigest()=='d34e2d2dfea261990911eb44c01e1aa66467d4da055cde86a6aa52f3e8c81d2c'
def restore(t):
    if isinstance(t,list):return {'units':t,'closed':True}
    return {'units':t['u'],'split':t['b'],'arms':[restore(t['p']),restore(t['m'])]}
records=[]
with tarfile.open(fileobj=io.BytesIO(lzma.decompress(raw))) as archive:
    sums={row.split()[1]:row.split()[0] for row in archive.extractfile('tree-files.sha256').read().decode().splitlines()}
    for k in (22,5767,0):
        name=f'piece-{k//120:02}.json';data=archive.extractfile(name).read()
        assert hashlib.sha256(data).hexdigest()==sums[name]
        points,tree=json.loads(data)[k%120]
        records.append({'i':k,'pattern':points,'ok':True,'tree':restore(tree)})
output.write_text(json.dumps(records,separators=(',',':')))
