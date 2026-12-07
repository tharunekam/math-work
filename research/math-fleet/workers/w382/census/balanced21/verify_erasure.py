"""Check two vertex-disjoint progressions for each surviving unordered pair."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
rows=root/'balanced-crossings.tsv'
proof=root/'deletion-crossings.tsv'
expected={tuple(map(int,l.split()[:2])) for l in rows.read_text().splitlines()}
assert len(expected)==4433
seen=set()
deletions=0
for line in proof.read_text().splitlines():
    l,r,k,a,d,b,e=map(int,line.split())
    assert k==2 and (l,r) not in seen and (l,r) in expected
    seen.add((l,r))
    left={i for i in range(45) if l//(2**i)%2}
    right={89-i for i in range(45) if r//(2**i)%2}
    board=left|right
    assert len(left)==len(right)==21 and len(board)==42
    p={a+i*d for i in range(4)}
    q={b+i*e for i in range(4)}
    assert d>0 and e>0 and len(p)==len(q)==4
    assert p<=board and q<=board and not p&q
    assert len(p&left)==len(q&left)==2
    for point in board:
        after=board-{point}
        assert len(after)==41 and (p<=after or q<=after)
        deletions+=1
assert seen==expected and deletions==186186
report=dict(checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    domain_sha256=hashlib.sha256(rows.read_bytes()).hexdigest(),disjoint_witness_sha256=hashlib.sha256(proof.read_bytes()).hexdigest(),
    unordered_boards=len(seen),ordered_boards=sum(1 if l==r else 2 for l,r in seen),
    two_disjoint_progressions=len(seen),single_site_deletions_checked=deletions,exit_status=0)
(root/'erasure-replay.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report),flush=True)
