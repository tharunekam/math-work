"""Regenerate the complete direct W135 diagnostic from its signed-literal LRAT and Lean template."""
from collections import Counter
from itertools import pairwise
from pathlib import Path
from hashlib import sha256
import argparse, bisect, collections, gzip, heapq, json, math
from geometry import instance

ROOT = Path(__file__).resolve().parent
entries = {}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def compress(rows):
    """Replace common adjacent tokens, retaining pair rules in topological order."""
    base = 1 + max(map(max, rows))
    rules = []
    heights = [0] * base
    streams = [r.copy() for r in rows]
    for _ in range(36):
        freq = Counter(pair for r in streams for pair in pairwise(r))
        pairs = [p for p, count in sorted(freq.items(), key=lambda v: (-v[1], v[0]))
                 if count >= 3][:256]
        if not pairs:
            break
        selected = set(pairs)
        new_ids = {}
        for idx, row in enumerate(streams):
            out = []
            i = 0
            while i < len(row):
                pair = tuple(row[i:i+2])
                if pair not in selected:
                    out.append(row[i])
                    i += 1
                    continue
                if pair not in new_ids:
                    new_ids[pair] = base + len(rules)
                    rules.append(pair)
                    heights.append(1 + max(heights[x] for x in pair))
                out.append(new_ids[pair])
                i += 2
            streams[idx] = out
        if not new_ids:
            break
    def expand(token):
        if token < base:
            return (token,)
        left, right = rules[token-base]
        return (*expand(left), *expand(right))
    for original, compact in zip(rows, streams):
        require(original == [t for s in compact for t in expand(s)], "pair expansion mismatch")
    return streams, base, rules, max(heights)

def pack(row, width):
    word = 1
    for value in reversed(row):
        require(0 <= value < 1 << width, "packed value overflow")
        word = (word << width) + value
    return word

def table(name, values, page_size):
    pages = [values[i:i+page_size] for i in range(0, len(values), page_size)]
    lines = []
    for i, page in enumerate(pages):
        data = ",".join(hex(v) for v in page)
        lines.append(f"def {name}{i} : Array Nat := #[{data}]")
    def select(lo, hi):
        if hi - lo == 1:
            return f"{name}{lo}"
        mid = (lo + hi) // 2
        return f"(if i < {mid*page_size} then {select(lo, mid)} else {select(mid, hi)})"
    lines.append(f"def {name}Read (i : Nat) : Nat := ({select(0, len(pages))}).getD "
                 f"(i % {page_size}) 0")
    return "\n".join(lines) + "\n"
def grammar(key,data):
 ss,first,rules,depth=compress(data if data[-1] else data[:-1])
 if not data[-1]:ss.append([])
 maxval=max(max((max(x) for x in ss if x),default=0),first+len(rules)-1)
 width=maxval.bit_length();rulew=max(max(x) for x in rules).bit_length()
 directory=table(key+'Pair',[pack([t for p in rules[i:i+16] for t in p],rulew) for i in range(0,len(rules),16)],64)
 exp=f"""def {key}Expand : Nat → Nat → List Nat → List Nat
  | 0, t, tail => t :: tail
  | n + 1, t, tail =>
    if t < {first} then t :: tail else
    let k := t - {first}
    let pair := {key}PairRead (k / 16) >>> ({2*rulew} * (k % 16))
    {key}Expand n (pair % {1<<rulew}) ({key}Expand n ((pair >>> {rulew}) % {1<<rulew}) tail)
"""
 # Canonical Huffman codes on upper bits. Low bits are unaltered.
 count=collections.Counter(k for row in ss for k in row);best=None
 for low in range(3,width+1):
  high=collections.Counter()
  for token,n in count.items():high[token>>low]+=n
  if len(high)<=1:continue
  heap=[(n,sym,[sym]) for sym,n in high.items()];heapq.heapify(heap);length={k:0 for k in high};counter=max(high)+1
  while len(heap)>1:
   nx,_,a=heapq.heappop(heap);ny,_,b=heapq.heappop(heap)
   for k in a+b:length[k]+=1
   heapq.heappush(heap,(nx+ny,counter,a+b));counter+=1
  clen=max(length.values())
  if clen>19:continue
  cost=sum(n*(length[k]+low) for k,n in high.items())/4 + len(high)*(width-low)/4 + 16*clen
  if best is None or cost<best[0]:best=(cost,low,length)
 _,low,length=best
 order=sorted(length,key=lambda k:(length[k],k));canon={};code=0;previous=length[order[0]]
 startbase=[0]*(max(length.values())+1);cut=[0]*len(startbase);alphabet=[]
 for k in order:
  n=length[k];code<<=n-previous
  if cut[n]==0:startbase[n]=code-len(alphabet)
  alphabet.append(k);cut[n]=code+1
  # encode root decision (most-significant code bit) first in little-endian bitstream
  rev=int(format(code,'0'+str(n)+'b')[::-1],2)
  canon[k]=(rev,n);code+=1;previous=n
 highbits=(max(order)).bit_length(); alphabet_packed=[pack(alphabet[i:i+32],highbits) for i in range(0,len(alphabet),32)]
 ctable=table(key+'Hi',alphabet_packed,64)
 # source rows only ever contain valid prefix codes; a fuel bound makes decoding total.
 # empty lengths cannot match. Match when prefix < end and >= base endpoint by canonicality.
 lengths=list(range(len(cut)))
 to_arr=lambda a:'#['+','.join(map(str,a))+']'
 hdec=f"""def {key}Cut : Array Nat := {to_arr(cut)}
def {key}Offset : Array Nat := {to_arr(startbase)}
def {key}Symbol (j : Nat) : Nat :=
  ({key}HiRead (j / 32) >>> ({highbits} * (j % 32))) % {1<<highbits}
def {key}Prefix : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _ => (0, 0)
  | fuel + 1, n, acc, bits =>
    let acc := 2 * acc + bits % 2
    let bits := bits / 2
    if acc < {key}Cut.getD n 0 then
      let h := {key}Symbol (acc - {key}Offset.getD n 0)
      (h * {1<<low} + bits % {1<<low}, bits / {1<<low})
    else {key}Prefix fuel (n + 1) acc bits
def {key}Tokens : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, bits =>
    if bits ≤ 1 then [] else
    let (token, bits) := {key}Prefix {len(cut)} 1 0 bits
    token :: {key}Tokens fuel bits
"""
 words=[]
 for row in ss:
  val=1
  for t in reversed(row):
   x,n=canon[t>>low]
   val=((val<<low)+(t% (1<<low)))<<n|x
  words.append(val)
 out=table(key,words,128)+directory+ctable+exp+hdec
 entries[key]=dict(depth=depth,first=first,rules=len(rules),rule_width=rulew,low=low,highbits=highbits,maxfuel=max(map(len,ss)),maxcode=len(cut))
 return out


def regenerate(out):
    if not __debug__:
        raise RuntimeError('Enable Python assertions when regenerating the certificate.')
    expected = json.loads((ROOT/'evidence/candidate-info.json').read_text())
    reference = json.loads((ROOT/'evidence/row-inventory.json').read_text())
    packed = (ROOT/'core-best.lrat.gz').read_bytes()
    assert sha256(packed).hexdigest() == reference['positive_lrat_gzip_sha256']
    trace = gzip.decompress(packed)
    assert sha256(trace).hexdigest() == reference['source_sha256']
    variables, full = instance()
    geometry = set()
    learned = []
    for line in trace.splitlines():
        values = list(map(int, line.split()))
        zero = values.index(0, 1)
        clause, hints = values[1:zero], values[zero+1:-1]
        assert values[-1] == 0 and all(0 < h < values[0] for h in hints)
        geometry.update(h for h in hints if h <= len(full))
        learned.append(clause)
    geom = [full[i-1][1] for i in sorted(geometry)]
    used = sorted({abs(t) for c in geom+learned for t in c})
    dense = {k:i for i,k in enumerate(used)}
    def encode(row):
        return [2*dense[abs(l)] + int(l>0) for l in row]
    rows = [encode(row) for row in geom] + [sorted(encode(row)) for row in learned]
    assert len(geom) == reference['geometry_rows'] and len(learned) == reference['learned_rows']
    table_source = grammar('lit', rows)
    assert sha256(table_source.encode()).hexdigest() == reference['lit']['sha256']
    physical = []
    for k in used:
        tag, a, b, c = variables[k-1]
        physical.append(256*a+16*b+c+(4096 if tag=='auxiliary' else 0))
    text = (ROOT/'source.lean.in').read_text().replace('@@LITERAL_DATABASE@@',table_source).replace('@@PHYSICAL_CODES@@',','.join(map(str,physical)))
    data = text.encode()
    assert sha256(data).hexdigest() == expected['full_lean_sha256'] and len(data)==expected['full_lean_bytes']
    out.write_bytes(data)
    print(sha256(data).hexdigest(), out)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    regenerate(parser.parse_args().output)
