"""Bind all 27 nine-colour boundary faces to the published maximal six-colour TSV."""
import hashlib
import itertools
import json
import pathlib
import sys

catalog = pathlib.Path(sys.argv[1]).read_bytes()
expected = "13fc337400495453a09b9f89a95a900b6243f9bce33ed43cd9f1a12a83f17f20"
assert hashlib.sha256(catalog).hexdigest() == expected
rows = [int(line.split()[0]) for line in catalog.splitlines()[1:]]
assert len(rows) == 41138
directions = [7,11,25,448,388,262,224,112,56]
groups = [[0,3,8],[1,4,7],[2,5,6]]
words = [w for w in itertools.combinations_with_replacement(range(6),3) if w[0] != w[2]]
perms = list(itertools.permutations(range(6)))
def arc(i,j):
    return bool(directions[i] >> (8-j) & 1)
def good(i,j,k):
    return not (arc(i,j) and arc(i,k)) and (arc(i,j) or arc(j,i) or arc(i,k) or arc(k,i))
def edge(i,j,k):
    return good(i,j,k) and good(j,k,i) and good(k,i,j)
word_index = {w:k for k,w in enumerate(words)}
moves = [tuple(word_index[tuple(sorted(p[i] for i in w))] for w in words) for p in perms]
universe = (1 << len(rows))-1
# Lookup for every required word is a bitset of the catalogue rows containing it.
incidence = []
for k in range(50):
    byte_index = bytearray((len(rows)+7)//8)
    for idx,row in enumerate(rows):
        if row >> k & 1:
            byte_index[idx//8] |= 1 << (idx%8)
    incidence.append(int.from_bytes(byte_index, "little"))

face_info = []
types = {}
for excluded in itertools.product(*groups):
    face = sorted(set(range(9))-set(excluded))
    edge_indices = [j for j,w in enumerate(words) if edge(*(face[i] for i in w))]
    masks = [sum(1 << move[j] for j in edge_indices) for move in moves]
    canonical = min(masks)
    face_info.append((excluded, face, masks, canonical))
    if canonical in types:
        continue
    candidates = 0
    for mask in set(masks):
        available = universe
        while mask and available:
            bit = mask & -mask
            available &= incidence[bit.bit_length()-1]
            mask -= bit
        candidates |= available
    assert candidates
    types[canonical] = candidates
assert len(types) == 9
keys = sorted(types)
by_cover = {}
for row_index, maximum in enumerate(rows):
    cover = sum(1 << j for j,key in enumerate(keys) if (types[key] >> row_index) & 1)
    if cover and cover not in by_cover:
        by_cover[cover] = row_index
# Fewest catalogue rows covering all nine face types. This small finite set cover is optional.
dp = {0: ()}
for cover,row_index in by_cover.items():
    for old,chosen in list(dp.items()):
        nxt = old | cover
        proposal = chosen + (row_index,)
        if nxt not in dp or (len(proposal),proposal) < (len(dp[nxt]),dp[nxt]):
            dp[nxt] = proposal
chosen = dp[(1 << len(keys))-1]
faces = []
for excluded,face,masks,canonical in face_info:
    options = [(row_index,p,mask) for row_index in chosen
               for p,mask in zip(perms,masks) if mask & ~rows[row_index] == 0]
    row_index,p,mask = options[0]
    assert all((not edge(*(face[i] for i in w))) or
               (rows[row_index] >> word_index[tuple(sorted(p[i] for i in w))]) & 1
               for w in words)
    faces.append(dict(excluded=list(excluded), ordered_support=face,
                      canonical_mask=canonical, support_to_catalogue=list(p),
                      image_mask=mask, catalogue_row_zero_based=row_index, maximum=rows[row_index]))
print(json.dumps(dict(catalogue_sha256=expected,per_support_permutations=720,
                      isomorphism_types=keys, distinct_maxima=[rows[j] for j in chosen],
                      faces=faces),indent=2))
