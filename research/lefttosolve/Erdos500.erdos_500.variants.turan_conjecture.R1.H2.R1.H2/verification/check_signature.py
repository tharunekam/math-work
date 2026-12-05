"""Compare the registered H2 type with the candidate, including every hypothesis."""
import argparse
import hashlib
import json
from pathlib import Path
import re

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent", type=Path)
    parser.add_argument("canonical", type=Path)
    args = parser.parse_args()
    parent = args.parent.read_bytes()
    canonical = args.canonical.read_bytes()
    expected = parent.decode().split("def H2 : Prop :=", 1)[1].split("/--", 1)[0]
    candidate = canonical.decode().split("theorem simultaneous_induced_removal :", 1)[1].split(":=", 1)[0]
    candidate = re.sub(r"\b[GH]\b", lambda m: {"G":"H", "H":"G"}[m[0]], candidate)
    def tokens(source):
        return re.findall(r"[\w₀-₉]+|[^\s\w]", source)
    left, right = tokens(expected), tokens(candidate)
    if left != right:
        raise ValueError("Candidate and registered type differ after renaming the two graph binders")
    print(json.dumps({
        "registered_parent_git_blob": hashlib.sha1(b"blob " + str(len(parent)).encode() + bytes([0]) + parent).hexdigest(),
        "canonical_source_sha256": hashlib.sha256(canonical).hexdigest(),
        "graph_binder_renaming": {"candidate_G": "registered_H", "candidate_H": "registered_G"},
        "identical_type_tokens": len(left),
        "type_tokens_sha256": hashlib.sha256(json.dumps(left, ensure_ascii=False).encode()).hexdigest()
    }, indent=2))

if __name__ == "__main__":
    main()
