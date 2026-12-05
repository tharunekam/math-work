"""Repair the source-bound syntax rejection from 47475770658, not the computation."""
from pathlib import Path
import hashlib, sys
src=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(src).hexdigest()=="59ef422ee76f5c83e78728f62b228dd6057fde1ef73f868843706d25d8379391"
s=src.decode()
edits=[["theorem seed_good (t : Tree) (variables : Nat) (v : Nat → Bool) :\n    Good v (t.row v) (seed t variables) := by","theorem seed_good (t : Tree) (nvars : Nat) (v : Nat → Bool) :\n    Good v (t.row v) (seed t nvars) := by"],["/-! Reversing the sixteen indices","/- Reversing the sixteen indices"],["/-! A compact Boolean condition","/- A compact Boolean condition"]]
for old,new in edits:
    assert s.count(old)==1
    s=s.replace(old,new)
i=s.index("\n")+1
s=s[:i]+"/-! A finite sixteen-point coloring certificate for the exact reduction hypothesis. -/\n"+s[i:]
assert len(s.encode())==362709
assert " (variables : Nat)" not in s
assert s.count("/-!")==1
Path(sys.argv[2]).write_bytes(s.encode())
print(hashlib.sha256(s.encode()).hexdigest(),len(s.encode()))
