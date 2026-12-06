"""Recover genuine prior evidence subtrees from the authenticated artifact re-export."""
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from zipfile import ZipFile

ORIGINAL = {
    'uniform-cycle': (47565606313, 15964327395, 1820819, '48f3f968f80224f5373b037d2d2c3d27ff9087a4ec8a9266cea4a50e3c9f86a3', 'eee9c89ece7704ebc0c3d1218f68d34e1c6612fa', 'original-uniform-cycle-readback'),
    'strict-ball': (47567114620, 15964297397, 3168993, 'b0185236d7a0e650900e8c9f82f88f50bcd415444a4643bc0130dd53aadd352d', '47059fe03a8369997e2515aa0ff4d3059f12f31e', 'original-ball-strict'),
    'ray481': (47563251950, 15962466890, 6896479, '22c3d23fa0b3d0027cd8bce70cbc7ac937ba23f3cf1c9677b44796d39d4089b2', 'e6fb0fa5f8a08bc08894df6597f9e78324afcf8b', 'original-ray-minimum/47545933837')
}
PREFIX = 'research/math-fleet/workers/w113/checks/'
OUT = Path(os.environ['RUNNER_TEMP'])/'w113-sealed-recovery'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def object_id(kind, data):
    return hashlib.sha1(kind.encode()+b' '+str(len(data)).encode()+bytes(1)+data).hexdigest()

def api(path):
    return subprocess.check_output(['gh','api','repos/tharunekam/math-work/'+path])

def tree_id(entries):
    packed = []
    children = {}
    for name, oid in entries.items():
        top, sep, rest = name.partition('/')
        if sep:
            children.setdefault(top,{})[rest] = oid
        else:
            packed.append((top.encode(),b'100644 '+top.encode()+bytes(1)+bytes.fromhex(oid)))
    for dirname, sub in children.items():
        packed.append((dirname.encode()+b'/',b'40000 '+dirname.encode()+bytes(1)+bytes.fromhex(tree_id(sub))))
    return object_id('tree',b''.join(item[1] for item in sorted(packed)))

def main(group):
    run, aid, size, digest, head, folder = ORIGINAL[group]
    meta = json.loads(api('actions/artifacts/'+str(aid)))
    assert (meta['workflow_run']['id'],meta['workflow_run']['head_sha'],meta['size_in_bytes'],meta['digest'],meta['expired']) == (run,head,size,'sha256:'+digest,False)
    data = api('actions/artifacts/'+str(aid)+'/zip')
    assert len(data) == size and sha(data) == digest
    out = OUT/group
    out.mkdir(parents=True,exist_ok=True)
    prefix = PREFIX+folder+'/'
    entries = {}
    with ZipFile(io.BytesIO(data)) as z:
        assert z.testzip() is None and len(z.namelist()) == len(set(z.namelist()))
        for info in z.infolist():
            if info.is_dir() or not info.filename.startswith(prefix):
                continue
            name=info.filename[len(prefix):]
            assert PurePosixPath(name).as_posix()==name and not name.startswith('/') and '..' not in PurePosixPath(name).parts
            raw=z.read(info)
            entries[name] = object_id('blob',raw)
            if name.endswith('-original.zip'):
                (out/PurePosixPath(name).name).write_bytes(raw)
            if name.endswith('original-readback.json'):
                ledger=json.loads(raw)
                (out/'checked-readback.json').write_bytes(raw)
    assert entries
    oid=tree_id(entries)
    manifest={'source_run':run,'artifact':aid,'outer_sha256':digest,'path':PREFIX+folder,
              'tree':oid,'files':len(entries),'blobs':entries}
    (out/'manifest.json').write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
    print('AUTHENTIC_ORIGINAL_TREE',json.dumps(manifest,separators=(',',':')),flush=True)

if __name__=='__main__':
    for name in sys.argv[1:]:
        main(name)
