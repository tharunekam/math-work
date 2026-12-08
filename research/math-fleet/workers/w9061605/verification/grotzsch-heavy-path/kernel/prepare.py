"""Regenerate both trees and partition all 727 leaves into twelve disjoint intervals."""
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from emit_real import emit
from generate import generate

here = Path(__file__).resolve().parent
dst = Path(sys.argv[1])
dst.mkdir(parents=True, exist_ok=True)
raw = lzma.decompress((here.parent/"certificate.json.xz").read_bytes())
assert hashlib.sha256(raw).hexdigest() == "567e9277aa2c80a7f93c5d95acd8a98e671fa79852657e17ba3ab9433393c6d5"
packet = json.loads(raw)
assert generate(packet,dst) == {"leaves":727,"splits":726,"root":"GPathRootChecked"}
assert (dst/"GPathRootLLLRRL.lean").read_bytes() == (here/"GPathRootLLLRRL.lean").read_bytes()
shutil.copyfile(here/"GPathKernel.lean",dst/"GPathKernel.lean")
emit(packet["tree"],dst)
shards = [[] for _ in range(12)]
final = []
cursor = 0
def assign(tree, path):
    global cursor
    if tree[0] == "r":
        first = last = cursor * 12 // 727
        cursor += 1
    else:
        left = assign(tree[3],path+"L")
        right = assign(tree[4],path+"R")
        first, last = left[0], right[1]
    (shards[first] if first == last else final).append(path)
    return first,last
assign(packet["tree"],"Root")
assert cursor == 727
assert len(set(sum(shards,[]) + final)) == 1453 == sum(map(len,shards)) + len(final)
sources={p.stem: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(dst.glob("*.lean"))}
assert len(sources)==2909
plan={"shards":shards,"final":final,"sources":sources,"leaves":cursor}
(dst/"plan.json").write_text(json.dumps(plan,sort_keys=True)+"\n")
print(json.dumps({"leaves":cursor,"modules":len(sources),"shard_nodes":list(map(len,shards)),
                  "join_nodes":len(final),"uncompressed_bytes":sum(p.stat().st_size for p in dst.iterdir())}))

