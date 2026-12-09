"""Emit a denominator-cleared Lean Init checker for every heavy-path leaf and its split tree."""
import argparse, json, lzma
from fractions import Fraction as F
from math import lcm
from pathlib import Path

def seq(items):
    return "[" + ", ".join(map(str, items)) + "]"

def nat(x):
    assert x.denominator == 1 and x >= 0
    return str(x.numerator)

def pair(i, q):
    return f"({i}, {q})"

def cap(items, scales):
    coeff = [(i + 10, 2 * F(q) / scales[i + 10]) for i, q in items if i]
    d = lcm(*(q.denominator for _, q in coeff))
    return "⟨" + str(d) + ", " + seq(pair(i, nat(q * d)) for i, q in coeff) + "⟩"

def cell(leaf, scales):
    rawterms, actions = leaf
    terms = [(i, j, 2 * F(q) / (scales[i] * scales[j])) for i, j, q in rawterms]
    quantities = [q for i, j, q in terms] + [F(row[2]) for row in actions]
    d = lcm(*(q.denominator for q in quantities))
    products = seq(f"({i}, {j}, {nat(q*d)})" for i, j, q in terms)
    halves = seq("⟨" + ", ".join([str(m),str(p),nat(F(q)*d),cap(lo,scales),cap(hi,scales)]) + "⟩"
                 for m, p, q, lo, hi in actions)
    return f"⟨{d},\n  {products},\n  {halves}⟩"

def generate(packet, out):
    assert packet['alpha'] == '2/5' and packet['orientation'] == [[0, 1]]
    out.mkdir(parents=True, exist_ok=True)
    count = 0
    branches = 0
    def visit(tree, prefix, ancestry, scales):
        nonlocal count, branches
        prefix = str(prefix)
        name = 'GPath' + prefix
        common = '\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen GPathKernel\n'
        if tree[0] == 'r':
            inc = 'import GPathKernel\n'
            body = f'def {name}Cell : Cell := ' + cell(tree[1], scales) + '\n'
            body += f'theorem {name}Checked : Cover ({ancestry}) := by\n'
            body += f'  exact .terminal {name}Cell (by decide +kernel)\n'
            count += 1
        else:
            _, a, q, left, right = tree
            q = F(q)
            row = seq([v*q.denominator - q.numerator for v in a])
            leftrows = f'({ancestry} ++ [({row} : Row)])'
            rightrows = f'({ancestry} ++ [({row} : Row).map Int.neg])'
            visit(left, prefix+'L', leftrows, scales+[q.denominator])
            visit(right, prefix+'R', rightrows, scales+[q.denominator])
            inc = f'import {name}L\nimport {name}R\n'
            body = f'theorem {name}Checked : Cover ({ancestry}) := by\n'
            body += f'  exact .split ({row} : Row) (by decide) {name}LChecked {name}RChecked\n'
            branches += 1
        (out/(name+'.lean')).write_text(inc+common+body)
    visit(packet['tree'], 'Root', 'base', [1]*11+[5]*16+[2,1])
    return {"leaves": count, "splits": branches, "root": "GPathRootChecked"}

if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('certificate', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    raw = args.certificate.read_bytes()
    if raw.startswith(b'\xfd7zXZ'):
        raw = lzma.decompress(raw)
    print(json.dumps(generate(json.loads(raw), args.output), indent=2))
