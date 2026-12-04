"""Emit a single Lean decoder and four CERT trees; verify every original signed token."""
from collections import Counter
from hashlib import sha256
from heapq import heappop, heappush
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
CASES = ('h1-long.tree', 'h2-long.tree', 'h3-long.tree', 'h4.tree')
ASCII = ''.join(chr(x) for x in range(35, 121) if x != 92)
LEAF = 32768


def source_hash(data):
    return sha256(data).hexdigest()


def wire(v):
    return 2 * abs(v) + (v < 0)


def rank_stream(tokens, reverse_alphabet):
    pending, recent = [0], []
    for v in tokens:
        depth = pending.pop()
        rank = 0
        if v:
            if v in recent:
                rank = 1 + recent.index(v)
                recent.remove(v)
            else:
                rank = 17 + reverse_alphabet[v]
            recent = [v] + recent[:15]
            pending.extend([depth + 1] * 2)
        yield min(depth // 6, 7), rank
    assert not pending


def huffman(counts, edges):
    heap, codes = [], {}
    for rank, count in sorted(counts.items()):
        heappush(heap, (count, LEAF + rank))
    while len(heap) > 1:
        wa, a = heappop(heap)
        wb, b = heappop(heap)
        idx = len(edges) // 2
        assert idx < LEAF
        edges.extend((a, b))
        heappush(heap, (wa + wb, idx))
    def visit(node, bits, n):
        if node >= LEAF:
            codes[node - LEAF] = bits, n
            return
        visit(edges[2*node], bits, n+1)
        visit(edges[2*node+1], bits | (1 << n), n+1)
    root = heap[0][1]
    visit(root, 0, 0)
    return root, codes


def encode(ranks, codes):
    buf = n = budget = 0
    digits = []
    def word(w):
        for _ in range(5):
            w, digit = divmod(w, 85)
            digits.append(ASCII[digit])
        assert w == 0
    for bucket, rank in ranks:
        bits, width = codes[bucket][rank]
        buf |= bits << n
        n += width
        budget += width
        if n >= 32:
            word(buf & 0xffffffff)
            buf >>= 32
            n -= 32
    if n:
        word(buf)
    return ''.join(digits), budget


def roundtrip(src, roots, edges, alphabet, tokens, budget):
    index = {v: k for k,v in enumerate(ASCII)}
    words = [sum(index[ch] * 85**j for j,ch in enumerate(src[i:i+5]))
             for i in range(0,len(src),5)]
    pending, recent, pos = [0], [], 0
    for expected in tokens:
        depth = pending.pop()
        node = roots[min(depth // 6, 7)]
        while node < LEAF:
            node = edges[2*node + ((words[pos//32] >> (pos%32)) & 1)]
            pos += 1
        r = node - LEAF
        v = 0
        if r:
            if r <= 16:
                v = recent.pop(r-1)
            else:
                v = alphabet[r-17]
            recent = [v] + recent[:15]
            pending.extend([depth + 1] * 2)
        assert v == expected
    assert not pending and pos == budget and len(words) == (pos + 31)//32
    if pos % 32:
        assert words[-1] >> (pos % 32) == 0


def number_array(name, values):
    if name == 'roots':
        return f'private def roots : Array Nat := #[' + ','.join(map(str, values)) + ']'
    digits = []
    for i in range(0, len(values), 2):
        n = values[i] + (values[i+1] << 16 if i+1 < len(values) else 0)
        for _ in range(5):
            n, v = divmod(n, 85)
            digits.append(ASCII[v])
        assert n == 0
    return f'private def {name} : ByteArray := "' + ''.join(digits) + '".toUTF8'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,default=HERE.parent.parent/'sat/dpll-probes')
    parser.add_argument('--output',type=Path,default=HERE/'PackedTrees.lean')
    parser.add_argument('--receipt',type=Path,default=HERE/'packing-receipt.json')
    args = parser.parse_args()
    trees = [list(map(int,(args.input/n).read_bytes().split())) for n in CASES]
    freq = Counter(x for tree in trees for x in tree if x)
    alphabet = sorted(freq, key=lambda v: (-freq[v],v))
    reverse = {v:i for i,v in enumerate(alphabet)}
    counts = [Counter() for _ in range(8)]
    for tree in trees:
        for bucket,r in rank_stream(tree,reverse):
            counts[bucket][r] += 1
    edges = []
    roots,codes = zip(*(huffman(c,edges) for c in counts))
    depth = max(w for table in codes for _,w in table.values())
    arrays = '\n\n'.join(number_array(name,vals) for name,vals in
        [('roots',roots),('edges',edges),('alphabet',list(map(wire,alphabet)))])
    streams, cases = [], []
    for k,(name,tree) in enumerate(zip(CASES,trees),1):
        src,bits = encode(rank_stream(tree,reverse),codes)
        roundtrip(src,roots,edges,alphabet,tree,bits)
        streams.append(f'def h{k} : ByteArray := "{src}".toUTF8')
        h = 0
        for v in tree:
            h = (h * 65599 + wire(v) + 1) & ((1<<64)-1)
        cases.append({'case':name,'input_sha256':source_hash((args.input/name).read_bytes()),
             'tokens':len(tree),'branches':sum(v!=0 for v in tree),
             'useful_bits':bits,'base85_bytes':len(src),'decoded_wire_hash64':h})
    source = (HERE/'Decoder.lean.in').read_text().replace('@@TABLES@@',arrays).replace(
        '@@FUEL@@',str(depth+1)).replace('@@STREAMS@@','\n\n'.join(streams))
    args.output.write_text(source)
    size = len(source.encode())
    receipt = {'source_sha256':source_hash(source.encode()),'lean_source_bytes':size,
        'bytes_left_at_524288':524288-size,'huffman_max_bits':depth,
        'roundtrip':'exact signed variable or zero for every node in all four preorder trees',
        'scope':'DPLL data and decoder only. Checking the root also requires sound propagation and original clauses.',
        'cases':cases}
    args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))


if __name__=='__main__':
    main()
