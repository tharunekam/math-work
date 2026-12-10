"""Replace costly Hall/radius leaves by short degree-only subtrees, preserving the root.

Inputs are two raw little-endian u16 C++ traces using the *same* deterministic
split strategy.  One has only model/degree leaves, the other enables Hall and
radius pruning.  Both traces must be complete.  No positive subtree can be
discarded.  The resulting transcript still requires independent Lean checking.
"""
from array import array
from pathlib import Path
import argparse
import hashlib
import json
import sys


def read(path):
    words = array("H")
    words.frombytes(path.read_bytes())
    if sys.byteorder != "little":
        words.byteswap()
    return words


def split(token):
    return 70 <= token < 11095


def geometric(token):
    return 28500 <= token < 28570 or 30000 <= token < 34480


def index_ordinary(words):
    n = len(words)
    spans = array("I", [0]) * n
    positive = bytearray(n)
    for i in range(n - 1, -1, -1):
        token = words[i]
        if split(token):
            left = i + 1
            if left >= n:
                raise ValueError("missing positive branch")
            right = left + spans[left]
            if right >= n:
                raise ValueError("missing negative branch")
            spans[i] = 1 + spans[left] + spans[right]
            positive[i] = positive[left] or positive[right]
        elif token < 70 or token == 65535:
            spans[i] = 1
            positive[i] = int(token == 65535)
        else:
            raise ValueError(("unexpected ordinary opcode", i, token))
    if not n or spans[0] != n:
        raise ValueError("ordinary transcript is incomplete or has trailing data")
    return spans, positive


def compress(ordinary, pruned, threshold):
    spans, positive = index_ordinary(ordinary)
    result = array("H")
    pos = 0
    pending = 1
    replaced = 0
    for token in pruned:
        if pos >= len(ordinary) or pending == 0:
            raise ValueError("trailing or incompatible pruned transcript")
        if geometric(token):
            if positive[pos]:
                raise ValueError("geometric leaf would discard an actual model")
            size = spans[pos]
            if size <= threshold:
                result.extend(ordinary[pos:pos+size])
                replaced += 1
            else:
                result.append(token)
            pos += size
            pending -= 1
        else:
            if token != ordinary[pos]:
                raise ValueError(("decision mismatch", pos, token, ordinary[pos]))
            if split(token):
                pending += 1
            else:
                pending -= 1
            result.append(token)
            pos += 1
    if pos != len(ordinary) or pending:
        raise ValueError("incomplete pruned transcript")
    assert result.count(65535) == ordinary.count(65535)
    return result, replaced


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ordinary", type=Path)
    cli.add_argument("pruned", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--max-degree-nodes", type=int, required=True)
    args = cli.parse_args()
    ordinary, pruned = read(args.ordinary), read(args.pruned)
    output, replaced = compress(ordinary, pruned, args.max_degree_nodes)
    counts = {"nodes": len(output), "geometric": sum(map(geometric, output)),
              "models": output.count(65535), "replaced": replaced}
    if sys.byteorder != "little":
        output.byteswap()
    raw = output.tobytes()
    args.output.write_bytes(raw)
    print(json.dumps({**counts, "sha256": hashlib.sha256(raw).hexdigest()}))


if __name__ == "__main__":
    main()
