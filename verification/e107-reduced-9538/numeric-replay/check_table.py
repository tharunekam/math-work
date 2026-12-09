"""Independently enumerate all constructor inputs and check the literal Atom table."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import comb
from pathlib import Path
import re
import sys

source, out = map(Path, sys.argv[1:])
raw = source.read_bytes()
assert sha256(raw).hexdigest() == "53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703"
lines = raw.decode().splitlines()
literal = "\n".join(lines[462:704]).split("#[", 1)[1].rstrip().removesuffix("]")
table = []
for token in literal.split(","):
    m = re.fullmatch(r"\.(unused|orient|upper|lower|endpoint|five)((?:\s+\d+)*)", token.strip())
    assert m, token
    table.append((m[1], *map(int, m[2].split())))

def lex(n, a, b, c):
    return comb(n,3)-comb(n-a,3)+comb(n-1-a,2)-comb(n-b,2)+c-b

def endpoint(a, d):
    return 1471+455-comb(15-a,3)+comb(14-a,2)-comb(17-d,2)

def index(kind, args):
    if kind == 'unused':
        return 0
    if kind == 'orient':
        return lex(16,*args)
    if kind in ('upper','lower'):
        a,c,d=args
        return 561+2*(lex(15,a,c-1,d-1)-1)+(kind=='lower')
    if kind=='endpoint':
        return endpoint(*args)
    a,d,e=args
    return endpoint(a,d)+e-d

def allowed(kind, args):
    if kind=='unused':
        return True
    if kind=='endpoint':
        a,d=args
        return a+3<=d
    a,b,c=args
    if kind=='orient':
        return a<b<c
    return a+(3 if kind=='five' else 2)<=b<c

counts = Counter()
domain = 0
seen = set()
for kind, arity in [('unused',0),('orient',3),('upper',3),('lower',3),('endpoint',2),('five',3)]:
    for args in product(range(16),repeat=arity):
        domain += 1
        if not allowed(kind,args):
            continue
        i = index(kind,args)
        assert i not in seen and 0<=i<len(table) and table[i]==(kind,*args)
        seen.add(i)
        counts[kind]+=1
assert seen==set(range(len(table)))
report={'kind':'independent integer enumeration of literal readIndex; no kernel verdict','source_sha256':sha256(raw).hexdigest(),'source_lines':{'table':[463,704],'formulas':[706,731],'theorem':[733,753]},'argument_tuples':domain,'valid':sum(counts.values()),'valid_by_constructor':dict(counts),'literal_entry_count':len(table),'all_indices_covered':True}
out.write_text(json.dumps(report,indent=2)+'\n');print(report)
