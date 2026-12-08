"""Compare axial H2 declaration bodies against the pinned W100 packet and full root."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re

DECL = re.compile(
    r"^(?:@\[.*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|abbrev|def|instance|structure|inductive|class)\s+(\S+)"
)
LEAF = "arxiv-2609.07551.R1.H2.R1.H1.R1.H4.R1.H2.lean"
def blocks(path):
    lines = path.read_text(encoding="utf-8").splitlines()
    for i, line in enumerate(lines):
        head = DECL.match(line)
        if head:
            j = i + 1
            while j < len(lines) and (not lines[j] or lines[j][0].isspace()):
                j += 1
            yield head.group(1), "\n".join(lines[i:j]).strip(), i + 1

def checked(path, digest):
    assert sha256(path.read_bytes()).hexdigest() == digest, path
    return path

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("worker_source", type=Path)
    cli.add_argument("registered_packet", type=Path)
    cli.add_argument("full_root", type=Path)
    args = cli.parse_args()
    manifest = checked(args.registered_packet / "registered-proof-tree.json", "805db100f1807083e0a44ac0ee239ee3f387ab12230303946f0481f395eecd0d")
    packet = json.loads(manifest.read_bytes())["files"]
    sibling_bodies = set()
    for item in packet:
        path = checked(args.registered_packet / Path(item["path"]).name, item["sha256"])
        if path.name != LEAF:
            sibling_bodies.update(body for _, body, _ in blocks(path))
    root = checked(args.full_root, "7bbd09343fc7fb6f4d70a9b2549b7024c7271bff10a2ed48829f63934b2f3fa9")
    root_bodies = {(name, body) for name, body, _ in blocks(root)}
    source = checked(args.worker_source, "e9e936a6d96692f4e26f8141013a67d005c0d766dd86ece1bdd3036bd1334405")
    rows = [(name, line, (name, body) in root_bodies, body in sibling_bodies)
            for name, body, line in blocks(source)]
    print(json.dumps(dict(scanned=len(rows), full_root=sum(a for _, _, a, _ in rows),
                          siblings=sum(b for _, _, _, b in rows),
                          both=sum(a and b for _, _, a, b in rows),
                          neither=[dict(name=name, line=line) for name, line, a, b in rows if not a and not b]),
                     indent=2))

if __name__ == "__main__":
    main()
