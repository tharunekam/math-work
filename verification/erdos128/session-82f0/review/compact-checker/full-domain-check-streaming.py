"""Exact whole-frame preflight for the separate ordinary-Lean streaming draft.

This checks every streamed bit against the immutable byte frame, then checks all
decoded nonweight records and basis masks against the independently accepted
vertex packet. It is an encoding preflight, not Lean elaboration or acceptance.
"""
from pathlib import Path
from fractions import Fraction
from math import comb
import hashlib
import json
import re
import time

HERE = Path(__file__).resolve().parent
OWNED = HERE.parents[1]
REPO = OWNED.parents[2]
FRAME_PIN = "f598b48f37777d7e2564e094a7eb2067eff5a81d3e24a826ee148485c9d79d6e"
PACKET_PIN = "c8e077ab4a307349f6fe6da8dc02903334de969418cebc823b5cbe8bfd4df9c2"
REPORT_PIN = "74e6234ea175921594bffc3e2ddf775683f504998ccc3e9e88cb689c0b7bdf4a"
sha = lambda b: hashlib.sha256(b).hexdigest()
canon = lambda x: json.dumps(x, separators=(",", ":")).encode()


class Stream:
    def __init__(self, length, blocks, reference=None):
        self.blocks = iter(blocks)
        self.value = self.block_bytes = self.byte = self.byte_bits = self.pos = 0
        self.limit = length * 8
        self.valid = True
        self.reference = reference
        self.block_loads = self.byte_loads = self.padding_bits = 0

    def bit(self):
        if not self.valid or self.pos >= self.limit:
            self.valid = False
            return 0
        if self.byte_bits == 0:
            if self.block_bytes == 0:
                block = next(self.blocks, None)
                if block is None:
                    self.valid = False
                    return 0
                self.value = block
                self.block_bytes = 4096
                self.block_loads += 1
            self.byte = self.value % 256
            self.value //= 256
            self.block_bytes -= 1
            self.byte_bits = 8
            self.byte_loads += 1
        value = self.byte % 2
        self.byte //= 2
        self.byte_bits -= 1
        if self.reference is not None:
            assert value == (self.reference[self.pos // 8] >> (self.pos % 8)) & 1
        self.pos += 1
        return value

    def bits(self, count):
        return sum(self.bit() << i for i in range(count))

    def rice(self, k):
        q = 0
        while self.valid and self.bit() == 0:
            q += 1
        return (q << k) + self.bits(k)

    def align(self):
        skip = (8 - self.pos % 8) % 8
        self.bits(skip)
        self.padding_bits += skip


def codebook(reader, count, width):
    lengths = [reader.bits(width) for _ in range(count)]
    maximum = max(lengths, default=0)
    counts = [sum(v == k for v in lengths) if k else 0 for k in range(maximum + 1)]
    first, offsets, symbols, code, offset = [], [], [], 0, 0
    for length in range(maximum + 1):
        if length:
            code = 2 * (code + counts[length - 1])
        first.append(code)
        offsets.append(offset)
        offset += counts[length]
        assert code + counts[length] <= 2**length
    for length in range(1, maximum + 1):
        symbols.extend(i for i, n in enumerate(lengths) if n == length)
    return counts, first, offsets, symbols, maximum


def huffman(reader, table):
    counts, first, offsets, symbols, maximum = table
    code = 0
    for length in range(1, maximum + 1):
        code = 2 * code + reader.bit()
        if first[length] <= code < first[length] + counts[length]:
            return symbols[offsets[length] + code - first[length]]
    raise AssertionError("Invalid Huffman code")


def signed(n):
    return n // 2 if n % 2 == 0 else -(n // 2) - 1


def choose_small(n, k):
    if n < k:
        return 0
    value = 1
    for i in range(k):
        value = value * (n - k + i + 1) // (i + 1)
    return value


def unrank_mask(count, rank):
    remaining, bound, mask = rank, 91, 0
    for step in range(count):
        j = count - step
        found = j - 1
        for i in range(bound):
            if j - 1 <= i and choose_small(i, j) <= remaining:
                found = i
        mask += 2**found
        remaining -= choose_small(found, j)
        bound = found
    assert remaining == 0
    return mask


def decode(reader):
    magic, body_size = reader.bits(32), reader.bits(32)
    assert magic == 0x4E323145 and body_size + 8 == reader.limit // 8
    nd, nmp, nh, ns, nt, nl = [reader.bits(16) for _ in range(6)]
    kd, kt, ki, kc = [reader.bits(3) for _ in range(4)]
    dw, mw, hw, sw, pw, hnw, snw = [reader.bits(4) for _ in range(7)]
    max_symbol = reader.bits(16)
    reader.align()
    product_codes = codebook(reader, max_symbol + 1, 5)
    reader.align()
    square_codes = codebook(reader, 17, 3)
    reader.align()
    duals = []
    for _ in range(nd):
        denominator, count = reader.rice(kd) + 1, reader.rice(kt) + 1
        row, entries = 0, []
        for _ in range(count):
            row += reader.rice(ki)
            entries.append([row, str(Fraction(signed(reader.rice(kc)), denominator))])
        duals.append(entries)
    reader.align()
    mask_pivots = [(reader.bits(13), reader.bits(4)) for _ in range(nmp)]
    assert all(pivot < 13 for _, pivot in mask_pivots)
    reader.align()
    halves = [(reader.bits(mw), reader.bits(dw), reader.bits(dw)) for _ in range(nh)]
    assert all(mp < nmp and lo < nd and hi < nd for mp, lo, hi in halves)
    reader.align()
    masks = [reader.bits(13) for _ in range(ns)]
    reader.align()
    depths = []
    preorder = []

    def tree(depth):
        assert depth < 64
        tag = reader.bit()
        if tag == 0:
            index = len(depths)
            depths.append(depth)
            preorder.append(0)
            return ("leaf", index)
        index = reader.bits(sw)
        assert index < ns
        preorder.append(index + 1)
        ge, le = tree(depth + 1), tree(depth + 1)
        return ("split", masks[index], ge, le)

    raw_tree = tree(0)
    assert len(depths) == nl and len(preorder) == nt == 2 * nl - 1
    reader.align()
    counts = [(reader.bits(pw), reader.bits(hnw), reader.bits(snw)) for _ in range(nl)]
    reader.align()
    products = []
    for index, (np, _, _) in enumerate(counts):
        size, rank, pairs = 34 + depths[index], 0, []
        for _ in range(np):
            rank += huffman(reader, product_codes)
            assert rank < size * (size + 1) // 2
            i, left = 0, rank
            while not left < size - i:
                left -= size - i
                i += 1
            pairs.append([i, i + left])
        products.append(pairs)
    reader.align()
    half_lists, next_half = [], 0
    for _, count, _ in counts:
        mode = reader.bits(4)
        assert mode <= 14
        out = []
        for _ in range(count):
            if reader.bit() == 0:
                index = next_half
                next_half += 1
            else:
                distance = reader.bits(hw) if mode == 14 else reader.rice(mode)
                assert distance < next_half
                index = next_half - 1 - distance
            assert index < nh
            mp, lo, hi = halves[index]
            mask, pivot = mask_pivots[mp]
            out.append([mask, pivot, duals[lo], duals[hi]])
        half_lists.append(out)
    assert next_half == nh
    reader.align()
    square_lists = []
    for _, _, count in counts:
        out = []
        for _ in range(count):
            raw = [huffman(reader, square_codes) for _ in range(13)]
            assert all(x <= 16 for x in raw)
            out.append([signed(x) for x in raw])
        square_lists.append(out)
    reader.align()
    zero_masks = []
    for _ in range(nl):
        complement, count = reader.bit(), reader.bits(6)
        assert count <= 45
        capacity = choose_small(91, count)
        assert capacity == comb(91, count)
        rank = reader.bits((capacity - 1).bit_length())
        assert rank < capacity
        mask = unrank_mask(count, rank)
        zero_masks.append((2**91 - 1 - mask) if complement else mask)
    reader.align()
    assert reader.valid and reader.pos == reader.limit

    def rebuild(node):
        if node[0] == "leaf":
            i = node[1]
            return ["q", [products[i], half_lists[i], square_lists[i]]]
        _, mask, ge, le = node
        return ["b", [(mask >> j) & 1 for j in range(13)], "1/2", rebuild(ge), rebuild(le)]

    return rebuild(raw_tree), zero_masks, {
        "leaves": nl, "nodes": nt, "splits": nt - nl, "max_depth": max(depths),
        "dual_dictionary_entries": nd, "half_dictionary_entries": nh,
        "mask_pivot_entries": nmp, "split_dictionary_entries": ns,
        "products": sum(len(p) for p in products),
        "halves": sum(len(h) for h in half_lists),
        "squares": sum(len(s) for s in square_lists),
    }


def main():
    started = time.monotonic()
    frame = (HERE / "full-domain-numeric-v2.bin").read_bytes()
    assert sha(frame) == FRAME_PIN
    data = (HERE / "full-domain-NumericData.lean").read_bytes()
    blocks = [int(x, 16) for x in re.findall(rb"0x([0-9a-f]+)", data)]
    assert len(blocks) == 57
    reader = Stream(len(frame), blocks, frame)
    decoded, masks, counts = decode(reader)
    packet_raw = (OWNED / "search/full-2-5/full-2-5-vertices.json").read_bytes()
    assert sha(packet_raw) == PACKET_PIN
    packet = json.loads(packet_raw)
    report_raw = (OWNED / "review/full-2-5-vertices-report.json").read_bytes()
    assert sha(report_raw) == REPORT_PIN
    vertex_report = json.loads(report_raw)

    def stripped(node):
        if node[0] == "b":
            return ["b", node[1], node[2], stripped(node[3]), stripped(node[4])]
        p, h, s = node[1]
        return ["q", [[[i, j] for i, j, _ in p],
                      [[m, v, lo, hi] for m, v, _, lo, hi in h], [a for a, _ in s]]]

    original = stripped(packet["tree"])
    assert decoded == original
    assert masks == [int(row["zero_coefficient_bitmask"]) for row in vertex_report["leaves"]]
    # Boundary checks are directed at byte/block exhaustion and retained high zeros.
    boundary_results = []
    for length in [0, 1, 4095, 4096, 4097, 8192]:
        raw = bytes((i * 37 + i // 11) % 256 for i in range(length))
        if raw:
            raw = raw[:-1] + b"\x00"
        bs = [int.from_bytes(raw[i:i + 4096], "little") for i in range(0, length, 4096)]
        r = Stream(length, bs, raw)
        for _ in range(length * 8):
            r.bit()
        assert r.pos == length * 8 and r.valid
        assert r.bit() == 0 and not r.valid
        boundary_results.append(length)
    short = Stream(4097, [0])
    for _ in range(4096 * 8):
        short.bit()
    assert short.valid and short.bit() == 0 and not short.valid
    source = REPO / "lemmas/E128Session82f0/Compact/NumericStreaming.lean"
    result = {
        "status": "EXACT_STREAMING_FRAME_AND_ALL_GEOMETRY_PREFLIGHT_PASS_NOT_LEAN_ACCEPTANCE",
        "frame_bytes": len(frame), "frame_sha256": sha(frame),
        "numeric_data_sha256": sha(data), "packet_sha256": PACKET_PIN,
        "vertex_report_sha256": REPORT_PIN,
        "streaming_lean_source_sha256": sha(source.read_bytes()),
        "script_sha256": sha(Path(__file__).read_bytes()),
        "all_streamed_bits_equal_immutable_frame": True,
        "consumed_bits": reader.pos, "block_loads": reader.block_loads,
        "byte_loads": reader.byte_loads, "alignment_bits_consumed": reader.padding_bits,
        "all_nonweight_records_equal_original": True,
        "decoded_nonweight_tree_sha256": sha(canon(decoded)),
        "all_basis_masks_equal_exact_vertex_report": True,
        "counts": counts,
        "directed_boundary_lengths": boundary_results,
        "exhausted_block_input_rejected": True,
        "frame_array_materializations": 0, "per_bit_frame_array_lookups": 0,
        "remaining_parser_dictionary_arrays_not_optimized": True,
        "lean_compile_kernel_and_final_checktree_pending": True,
        "measured_kernel_speedup_claimed": False,
        "python_seconds": round(time.monotonic() - started, 6),
    }
    output = HERE / "full-domain-streaming-review.json"
    output.write_bytes((json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    print(json.dumps({"report_sha256": sha(output.read_bytes()), **result}, indent=2))


if __name__ == "__main__":
    main()
