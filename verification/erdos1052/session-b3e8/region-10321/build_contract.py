#!/usr/bin/env python3
"""Build an independent, fully expanded canonical w=10321 contract."""
import argparse
import hashlib
import json
from pathlib import Path

CANONICAL = json.loads(r'''{"path":"canonical/canonical-parent.lean","git_blob":"462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a","bytes":8133,"sha256":"708988dcadb83915d26350370cdff2562b5d67608e1d9f5b2580059d718a7df4"}''')
ORIGINAL_TYPE_SHA256 = "9a5993a8183b055eb451e5d70657c11693a9fb0f9b18df32f1e14a4a85e40960"
REGIONAL_TYPE_SHA256 = "47a29b6a7df7e3bf8a0796e70446351c84d62b0a12ed757f5be0e3281026e254"
EXPECTED_CONTRACT_SHA256 = "abc31c430d0dc21260bf8934f8410b2221a9847320f26960f54ac9707dbbe51c"
BEFORE = "import H3Region10321B3e8\n\n/-!\n# Exact canonical contract for the w = 10321 regional leaf\n\nThis independent guard is derived from the immutable original canonical H3\nstatement. It retains every arithmetic premise and the complete conclusion,\nadds only the explicit regional restriction, and has no row-closure premise.\n-/\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\nnamespace E1052SessionB3e8.Region10321Guard\n\ntheorem exact_registered_contract :\n    "
AFTER = " :=\n  @E1052SessionB3e8.Region10321.registered\n\nend E1052SessionB3e8.Region10321Guard\n\n#print axioms E1052SessionB3e8.Region10321Guard.exact_registered_contract\n"

def need(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def build(original):
    need(len(original) == CANONICAL["bytes"] and digest(original) == CANONICAL["sha256"],
         "frozen original canonical source")
    blob = hashlib.sha1(b"blob " + str(len(original)).encode("ascii") + bytes([0]) + original).hexdigest()
    need(blob == CANONICAL["git_blob"], "canonical Git blob")
    marker = b"def H3 : Prop := "
    need(original.count(marker) == 1, "unique canonical H3 declaration")
    type_bytes = original.split(marker, 1)[1].split(b"\n\n/--", 1)[0]
    need(digest(type_bytes) == ORIGINAL_TYPE_SHA256, "exact original type")
    binder = "∀ n w z s : ℕ, ".encode("utf-8")
    need(type_bytes.startswith(binder), "original four natural binders")
    type_bytes = binder + "w = 10321 → ".encode("utf-8") + type_bytes[len(binder):]
    need(digest(type_bytes) == REGIONAL_TYPE_SHA256, "only canonical regional restriction")
    output = BEFORE.encode("utf-8") + type_bytes + AFTER.encode("utf-8")
    need(digest(output) == EXPECTED_CONTRACT_SHA256, "frozen independent guard")
    return output

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    data = build(args.original.read_bytes())
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(data)
    print(json.dumps({"bytes": len(data), "sha256": digest(data),
                      "canonical_git_blob": CANONICAL["git_blob"],
                      "region": "w = 10321", "row_closure_premises": 0,
                      "full_H3_proof": False, "new_Lean_execution": False}, sort_keys=True))

if __name__ == "__main__":
    main()
