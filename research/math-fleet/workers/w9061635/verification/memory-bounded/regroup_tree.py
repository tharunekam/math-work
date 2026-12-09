"""Regroup the original Wilson certificate without changing a leaf or a branch equation."""
import argparse
import hashlib
import re
from pathlib import Path

LEAF = re.compile(r"^theorem c(\d+) : A059958ModularSearch\.holds (\d+) (\d+) (\d+) := (.+)$",re.M)
BRANCH = re.compile(r"^A059958ModularSearch\.branches (\d+) (\d+) (\d+) (\d+) rfl c(\d+) c(\d+)$")
ORIGINAL = "e54dc40e01772e1edfdbfa436e1c752852a2f81d8b980706009fcc0801a9a27d"

def regroup(original, limit):
    assert hashlib.sha256(original).hexdigest() == ORIGINAL
    assert 1 <= limit <= 3407
    text = original.decode()
    primes = list(map(int,re.search(r"def allowed : List Nat := \[([\d, ]+)\]",text)[1].split(", ")))
    nodes = []
    for match in LEAF.finditer(text):
        n, i, k, a = map(int,match.groups()[:4])
        expr = match[5]
        assert n == len(nodes)
        branch = BRANCH.fullmatch(expr)
        if branch:
            bi, bk, ba, p, left, right = map(int,branch.groups())
            assert (bi,bk+1,ba,p) == (i,k,a,primes[i])
            assert nodes[left][:3] == (i+1,k-1,a*p)
            assert nodes[right][:3] == (i+1,k,a)
            size = 1 + nodes[left][5] + nodes[right][5]
        else:
            assert expr == "by decide +kernel"
            left = right = None
            size = 1
        nodes.append((i,k,a,left,right,size,expr))
    assert len(nodes) == 3407 and nodes[-1][:3] == (0,24,1) and nodes[-1][5] == 3407
    blocks, outer = [], []
    def split(n):
        _,_,_,left,right,size,_ = nodes[n]
        if size <= limit:
            blocks.append(n)
        else:
            split(left)
            split(right)
            outer.append(n)
    split(len(nodes)-1)
    visited = set()
    def inline(n,depth):
        assert n not in visited
        visited.add(n)
        i,k,a,left,right,_,expr = nodes[n]
        if left is None:
            return f"(show holds {i} {k} {a} from by decide +kernel)"
        args = " ".join(BRANCH.fullmatch(expr).groups()[:4])
        nested_indent = " "*(depth+2)
        return (f"(branches {args} rfl\n" + nested_indent + inline(left,depth+2)
                + "\n" + nested_indent + inline(right,depth+2) + ")")
    start = text.index("namespace A059958Partitions\n")
    end = text.index("theorem complete : A059958Core.reject",start)
    parts = [text[:start],"namespace A059958Partitions\nopen A059958ModularSearch\n\n",
             "/- The original contiguous prime-search leaves remain independently decidable. "
             f"The {len(blocks)} subtrees below use nested applications of the registered split lemma "
             f"so the front end retains only their {len(blocks)} closed results during the final join. -/\n\n"]
    for n in blocks:
        i,k,a = nodes[n][:3]
        parts.append(f"theorem c{n} : holds {i} {k} {a} :=\n  " + inline(n,2) + "\n\n")
    for n in outer:
        i,k,a,_,_,_,expr = nodes[n]
        assert n not in visited
        visited.add(n)
        rhs = expr.replace("A059958ModularSearch.branches","branches")
        parts.append(f"theorem c{n} : holds {i} {k} {a} := {rhs}\n")
    assert visited == set(range(3407))
    parts.extend(["\n",text[end:]])
    result = "".join(parts).encode()
    if limit == 63:
        git_blob = hashlib.sha1(b"blob " + str(len(result)).encode() + b"\0" + result).hexdigest()
        assert (len(blocks),len(outer),git_blob) == (101,100,"6ceb16fa71e4c29c3fe02b2e46958b33a87da20c")
    return result

if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("original",type=Path)
    args.add_argument("output",type=Path)
    args.add_argument("--nodes-per-block",type=int,default=63)
    options = args.parse_args()
    options.output.write_bytes(regroup(options.original.read_bytes(),options.nodes_per_block))
