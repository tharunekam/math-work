"""Audit the proposed bitBlocks scan width without editing or compiling the Lean source."""
import ast
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = (HERE / "candidate-v2.lean").read_bytes()
SHA = lambda raw: hashlib.sha256(raw).hexdigest()
assert SHA(SOURCE) == "4535598237ea1a2218f49ce1f3cd975b31838bd7a303688f2cd63e8b57b9cb0e"
assert SOURCE == (HERE / "checker/proofs/oeis-a185046.R2.H1.lean").read_bytes()
prior_raw = (HERE / "v2-independent-replay.json").read_bytes()
prior = json.loads(prior_raw)
assert SHA(prior_raw) == "642b1f10f0bce64aa1ddfda749de5ff42de8241457c3aad16e172e78f4c0edf9"
assert prior["sha256"] == SHA(SOURCE)
text = SOURCE.decode()
before = "  if start%2048 = 0 then bitBlocks (start/2048) width 32 else 0"
after = before.replace("width 32", "width 16")
assert text.count(before) == 1 and text.splitlines()[872] == before

# The 39 ordered leaves of this decision tree dispatch keys floor(k/32).
tree = re.search(r"private noncomputable def pieces .*? :=\n  (.+)\n", text).group(1)
tokens = iter(re.findall(r"pieceChunk\d+|\d+|[()]|if|k|<|then|else", tree))
def parse_tree():
    leaf = next(tokens)
    if leaf != "(":
        assert leaf.startswith("pieceChunk")
        return leaf
    assert [next(tokens) for _ in range(3)] == ["if", "k", "<"]
    bound = int(next(tokens))
    assert next(tokens) == "then"
    left = parse_tree()
    assert next(tokens) == "else"
    right = parse_tree()
    assert next(tokens) == ")"
    return bound, left, right
dispatch = parse_tree()
assert next(tokens, None) is None
def choose(k):
    node = dispatch
    while isinstance(node, tuple):
        bound, left, right = node
        node = left if k < bound else right
    return node
chunks = {name: ast.literal_eval(literals) for name, literals in re.findall(
    r"private noncomputable def (pieceChunk\d+) : List Nat :=\n  (\[.+?\])", text)}
def field(word, widths):
    offset = 0
    for depth, size in enumerate(widths):
        last = depth == len(widths)-1
        if last or (word >> depth) % 2 == 0:
            tag = depth if last else depth+1
            return offset+((word >> tag) % (1 << size)), word >> (tag+size)
        offset += 1 << size
    raise ValueError("invalid code")

pieces = []
for k in range(1221):
    word = chunks[choose(k//32)][k%32]
    positions = []
    pos = 0
    while word > 1:
        gap, word = field(word, [5,6,7,8,11])
        rank, word = field(word, [4,5,6,7,8])
        pos += gap
        assert len(positions) < 134 and pos < 2048 and rank < 409
        positions.append(pos)
    assert len(positions) == len(set(positions))
    pieces.append(positions)

def mask(base, count):
    result = 0
    visits = entries = 0
    for k in range(base, min(base+count, len(pieces))):
        visits += 1
        for pos in pieces[k]:
            entries += 1
            j = (k-base)*2048+pos
            if j < 32768:
                result |= 1 << j
    return result, visits, entries

rows = []
blocks_hash = hashlib.sha256()
old_visits = new_visits = old_entries = new_entries = 0
for b in range(77):
    base = 16*b
    start = 32768*b
    length = min(32768, 2500001-start)
    original, v1, e1 = mask(base, 32)
    shorter, v2, e2 = mask(base, 16)
    assert original == shorter
    assert (original >> length) == 0
    packed = original.to_bytes(4096, "little")
    blocks_hash.update(packed)
    rows.append(dict(block=b, start=start, valid_indices=length, base_piece=base,
                     sparse_bits=original.bit_count(), full_mask_sha256=SHA(packed)))
    old_visits += v1
    new_visits += v2
    old_entries += e1
    new_entries += e2

assert sum(row["sparse_bits"] for row in rows) == prior["sparse"]["total"] == 100661
assert sum(row["valid_indices"] for row in rows) == prior["odd_indices"] == 2500001
assert all(row["valid_indices"] == 32768 for row in rows[:-1])
assert (rows[-1]["start"], rows[-1]["valid_indices"], rows[-1]["base_piece"]) == (2490368, 9633, 1216)
assert (old_visits, new_visits, old_visits-new_visits)==(2426,1221,1205)
print(json.dumps({
    "reviewer_id": "/root/a185046_review", "target":"oeis-a185046.R2.H1",
    "status":"fallback analysis only","activation_condition":"Terminal official timeout or resource failure, followed by a fresh source-bound official check.",
    "source_file":"candidate-v2.lean","source_sha256":SHA(SOURCE),"bytes":len(SOURCE),"rule":"No change was written to the candidate or checker.",
    "change":{"declaration":"A185GCD.mask","line":873,"before":before,"after":after,
              "resulting_source_sha256_if_this_is_the_only_edit":SHA(SOURCE.replace(before.encode(),after.encode()))},
    "argument":[
        "At source lines 834-838, bitList admits an entry only when j=(k-base)*2048 + w%2048 is strictly less than width. For k=base+r with 16 ≤ r < 32, j ≥ 32768. Every such bitList is zero when width=32768, by induction on its entry list. Lines 857-859 combine exactly the first n such lists by OR. Thus the full 32768-bit sparse values for n=32 and n=16 agree for each aligned start; unaligned starts use zero in both definitions.",
        "The 77 certificate inputs (dc0 through dc76) have start=32768*b, width=32768 and base=start/2048=16*b. The first 76 valid windows contain 32768 indices. Block 76 starts at 2490368, with valid offsets 0..9632 ending at index 2500000. Those fit its first five pieces 1216..1220 (the final piece contributes at most valid offset 1440 within that piece). All keys k≥1221 decode to an empty list. The above equivalence even preserves bits outside the valid prefix before the final coveredBlock mask.",
        "A185GCD.bitBlocks_sound already quantifies over every n, and sound_if requires only that a set bit gives a witness. Replacing 32 with 16 allows that generic proof to instantiate n=16. The generic masks at unrelated widths >32768 may differ, but no coverage certificate invokes those widths. The target, dense mask, cube mask, decoder, primality and witness arguments are unchanged by the hypothetical edit."
    ],
    "existing_replay":{"file":"v2-independent-replay.json","sha256":SHA(prior_raw),"source_sha256":prior["sha256"],"prior_uncovered":prior["uncovered"],"dense_bits":prior["dense_bits"],"cubes":prior["cubes"],"dense_cube_overlap":prior["dense_cubes"],"sparse_entries":prior["sparse"]["total"],
      "link":"The hash-bound original independent replay established zero uncovered. Sparse masks were compared bit-for-bit at every one of the 77 starts; the 16-piece and 32-piece sparse hashes coincide. The prospective single-line diff touches neither the other two masks nor coveredBlock. This transfers all previous mathematical coverage results, without re-running prime checks or the dense sieve. A changed source has its own official verdict and review binding."},
    "direct_mask_replay":{"verified_equal_blocks":len(rows),"aggregate_mask_sha256":blocks_hash.hexdigest(),"encoding":"Concatenation in block order of 77 unsigned 32768-bit sparse masks, each serialized into 4096 little-endian bytes.",
        "original_visits_to_existing_pieces":old_visits,"proposed_visits_to_existing_pieces":new_visits,
        "removed_visits_to_existing_pieces":old_visits-new_visits,"original_decoded_entries_visited":old_entries,
        "proposed_decoded_entries_visited":new_entries,"removed_decoded_entries_visited":old_entries-new_entries,
        "timing":"Traversal counts describe the straightforward evaluation; no new kernel wall-time measurement was taken."},
    "blocks":rows
},indent=2))
