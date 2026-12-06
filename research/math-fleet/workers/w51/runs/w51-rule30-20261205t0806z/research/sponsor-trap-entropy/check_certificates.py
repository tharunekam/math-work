"""Validate the ratio certificates directly against the sponsor's packed transitions."""
import json
import re
import sys
from pathlib import Path


def verify(sponsor, certificate):
    doc = json.loads(certificate.read_text())
    text = sponsor.read_text()
    packed = int(re.search(r"def trapDfaStepPack : Nat := (0x[0-9a-fA-F]+)", text)[1], 16)
    original = [[((packed >> (16*q+8*b)) & 255) - 1 for b in range(2)] for q in range(75)]
    assert original == doc["original"]["edges"]
    pattern = [1]
    for gap in doc["gap_word"]:
        pattern.extend([0]*(gap-1)+[1])

    def advance(k, b):
        prefix = pattern[:k]+[b]
        return max(j for j in range(len(prefix)+1) if prefix[len(prefix)-j:] == pattern[:j])

    pairs = [(0,0)]
    table = []
    index = {pairs[0]:0}
    for q,k in pairs:
        row = []
        for b,p in enumerate(original[q]):
            j = advance(k,b)
            if p < 0 or j == len(pattern):
                row.append(-1)
                continue
            node = (p,j)
            if node not in index:
                index[node] = len(pairs)
                pairs.append(node)
            row.append(index[node])
        table.append(row)
    assert [list(x) for x in pairs] == doc["product"]["pairs"]
    assert table == doc["product"]["edges"]
    for name, edges in [("original",original),("product",table)]:
        data = doc[name]
        weights = data["weights"]
        assert len(weights) == data["states"] == len(edges)
        assert 0 < min(weights) <= max(weights) == weights[0]
        if name == "original":
            p,q = data["lower_ratio"]
            slack = [q*sum(weights[r] for r in row if r>=0)-p*weights[i] for i,row in enumerate(edges)]
        else:
            p,q = data["upper_ratio"]
            slack = [p*weights[i]-q*sum(weights[r] for r in row if r>=0) for i,row in enumerate(edges)]
        assert min(slack) == data["smallest_slack"] and min(slack) >= 0
        print(name, len(edges), min(weights), max(weights), min(slack))
    assert 83*32 < 35*76
    print("integer rate gap",83*32,35*76)


if __name__ == "__main__":
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
