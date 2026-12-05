"""Rebuild random-access graph rows directly from the positive certificate archives."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from math import comb
from pathlib import Path
import re

from compact_local import basis_for, split
from natural_seven import module_body
from rankless_model import replace_references
from saturated_local import encode_saturated


def encode_fields(fields, basis):
    _, header, width, graph, tail = fields
    n, pivot, count = header % 32, (header >> 5) % 32, (header >> 10) % 4
    seen = [(header >> (12 + 5*i)) % 32 for i in range(count)]
    delta = graph ^ (basis % (1 << width))
    positions = [i for i in range(width) if (delta >> i) & 1]
    k = len(positions)
    rank = sum(comb(p, i) for i, p in enumerate(positions, start=1))
    neighbors = [[] for _ in range(n)]
    for v in range(1, n):
        for u in range(v):
            if (graph >> (v*(v-1)//2 + u)) & 1:
                neighbors[u].append(v)
                neighbors[v].append(u)
    eligible = [v for v in range(n) if len(neighbors[v]) < (2 if v < 2 else 3)]
    if pivot not in eligible:
        raise ValueError("original resource certificate has an ineligible pivot")
    prior = neighbors[pivot]
    excluded = [v for v in seen if v not in prior]
    slots = 0 if pivot < 2 else 2 - len(prior)
    if len(excluded) > slots or sorted(prior + excluded) != seen:
        raise ValueError("excluded neighbors cannot be recovered")
    gap = 21-n
    gamma = (k+1).bit_length()-1
    parts = [(1 << gap, gap+1), (1 << gamma, gamma+1), (k+1-(1 << gamma), gamma),
             (rank, (comb(width,k)-1).bit_length()),
             (eligible.index(pivot), (len(eligible)-1).bit_length())]
    parts.extend((v,5) for v in excluded + [31] * (slots - len(excluded)))
    parts.append((tail,tail.bit_length()))
    bits = extent = 0
    for value, size in parts:
        if value < 0 or value.bit_length() > size:
            raise ValueError("field outside its arithmetic range")
        bits |= value << extent
        extent += size
    return bits, extent


def ranked_blocks(worker, distance):
    file = worker / f"search/certificates/near-distance{distance}.json.gz"
    with gzip.open(file, "rt") as stream:
        data, _ = replace_references(json.load(stream))
    counts = Counter()
    rows = [split(encode_saturated(i,row,counts,omit_cycle_ranks=True,automatic_cycles=distance == 4))
            for i,row in enumerate(data["rows"])]
    encoded = []
    bases = []
    for start in range(0, len(rows), 32):
        local = rows[start:start + 32]
        basis = basis_for(local)
        bases.append(basis)
        encoded.extend(encode_fields(row, basis) for row in local)
    blocks = []
    for start in range(0, len(encoded), 16):
        local = encoded[start:start + 16]
        width = max(length.bit_length() for _,length in local)
        sizes, bits, offset = width, 0, 0
        for j,(word,length) in enumerate(local):
            sizes |= length << (4 + j * width)
            bits |= word << offset
            offset += length
        blocks.append((sizes,bits))
    return bases, blocks


def replace_source(worker, source, distances):
    support = module_body(worker, "SubsetRowFields")
    decoder = module_body(worker, "SubsetLocal")
    if tuple(distances) == (4,):
        decoder = decoder.replace("ranklessActions", "automaticActions")
    start = source.index("/-- Follow a binary prefix tree.")
    end = source.index("end Erdos64BoundedCycles\n", start)
    source = source[:start] + support + "\n\n" + decoder + "\n\n" + source[end:]
    source = re.sub(r"def graphChanges[\s\S]*?(?=def insertNeighbor)", "", source, count=1)
    for d in distances:
        name = f"Erdos64BoundedCycles.LocalDistance{d}"
        start = source.index("namespace " + name + "\n")
        marker = "end " + name + "\n"
        end = source.index(marker, start) + len(marker)
        section = source[start:end]
        bases, blocks = ranked_blocks(worker, d)
        present = re.search(r"private def bases : Array ℕ := #\[([^\]]+)\]", section)
        if [int(word,16) for word in re.findall(r"0x[0-9a-f]+",present[1])] != bases:
            raise ValueError("graph bases disagree with the original certificate")
        first = section.index("private def itemTree")
        after = section.index("private def bases")
        numbers = ",\n  ".join(f"({sizes:#x},{bits:#x})" for sizes,bits in blocks)
        section = section[:first] + "private def rowBlocks : Array (ℕ × ℕ) := #[\n  " + numbers + "]\n\n" + section[after:]
        old_decoder = "decodeAutomaticBits" if d == 4 else "decodeRanklessBits"
        old = ("  let block := digitBlocks[i/64]?.getD (0,0)\n"
               "  let bits := digitBlockRow itemTree offsetTree block (i%64)\n"
               f"  {old_decoder} 21 i (bases[k]?.getD 0) bits")
        new = ("  let block := rowBlocks[i/16]?.getD (0,0)\n"
               "  let bits := finiteRowWord block (i%16)\n"
               "  decodeSubsetRow 21 i (bases[k]?.getD 0) bits")
        if section.count(old) != 1:
            raise ValueError("unexpected predecessor row lookup")
        source = source[:start] + section.replace(old,new) + source[end:]
    return source


def build(worker, output):
    prior = json.loads((worker / "checker/seven-packet.json").read_bytes())
    planned = json.loads((worker / "checker/subset-packet.json").read_bytes())
    desired = {item["path"]:item for item in planned["cases"]}
    for item in prior["cases"]:
        data = (worker / item["source"]).read_bytes()
        if hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise ValueError("predecessor changed: " + item["path"])
        role = item["role"]
        if role.startswith("distance ") and role[-1].isdigit():
            data = replace_source(worker, data.decode(), [int(role[-1])]).encode()
        elif role == "distance six or greater":
            data = replace_source(worker, data.decode(), range(6,10)).encode()
        target = desired[item["path"]]
        if len(data) != target["bytes"] or hashlib.sha256(data).hexdigest() != target["sha256"]:
            raise ValueError("reconstruction differs: " + item["path"])
        file = output / target["path"]
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    build(args.worker.resolve(),args.output.resolve())
