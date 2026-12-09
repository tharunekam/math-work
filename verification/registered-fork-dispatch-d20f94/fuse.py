"""Fuse precisely the one-use ordinary and witness block theorem bodies of the repaired source."""
import argparse
import hashlib
import json
import re
from pathlib import Path

ORIGINAL_SHA256 = "792d709364805aa02adcdcd6ac43d7e6c19c312621d31a4c97e3f473ee4a5f26"
OPTIONS = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'

def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()

def fuse(text):
    source = text
    changes = []
    for prefix, count in [('o',171),('w',126)]:
        body=f'by apply {prefix}Split <;> decide +kernel'
        leaves=''.join(OPTIONS+f'private theorem {prefix}{i} : {prefix}Block {i} = true := {body}\n' for i in range(count))
        decl=f'private theorem {prefix}Blocks : ∀ b, b ≤ {count-1} → {prefix}Block b = true\n'
        fallback=f'  | b+{count}, h => by omega\n'
        rows=''.join(f'  | {i}, _ => {prefix}{i}\n' for i in range(count))
        previously=leaves+'\n'+decl+rows+fallback
        new=OPTIONS+decl+''.join(f'  | {i}, _ => {body}\n' for i in range(count))+fallback
        assert source.count(previously)==1
        for i in range(count):
            assert len(re.findall(rf'\b{prefix}{i}\b',text))==2
        source=source.replace(previously,new)
        changes.append((previously,new))
    reverted=source
    for old,new in reversed(changes):
        assert reverted.count(new)==1
        reverted=reverted.replace(new,old)
    assert reverted==text
    return source,changes

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('original',type=Path);p.add_argument('candidate',type=Path);p.add_argument('report',type=Path);a=p.parse_args()
    b=a.original.read_bytes();s=b.decode();result,pairs=fuse(s)
    if hashlib.sha256(b).hexdigest() != ORIGINAL_SHA256:
        raise ValueError("unexpected original registered proof")
    assert b==s.encode()
    a.candidate.parent.mkdir(exist_ok=True,parents=True);a.candidate.write_bytes(result.encode())
    oldoffset=0;newsum=[];stream=''
    for before,after in pairs:
        start=s.index(before,oldoffset);stream+=s[oldoffset:start];oldoffset=start+len(before)
        newsum.append(dict(original_dispatch_and_leaves_sha256=sha(before),fused_dispatch_sha256=sha(after)))
    stream+=s[oldoffset:]
    report=dict(original_bytes=len(b),candidate_bytes=len(result.encode()),original_sha256=sha(s),candidate_sha256=sha(result),unedited_text_sha256=sha(stream),unedited_bytes=len(stream.encode()),roundtrip_byte_exact=True,ordinary_rows=10908,witness_inputs=[2,1000],ordinary_blocks=171,witness_blocks=126,kernel_subgoals=2376,edits=newsum)
    a.report.write_text(json.dumps(report,indent=2)+'\n')
