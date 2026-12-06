"""Reproduce the graph candidate with shared lemmas and direct packed-natural table access."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from paired_packet import build as build_paired


def packed_fixed(values, width):
    result = 0
    for index, value in enumerate(values):
        result |= value << (width * index)
    return result


def fixed_at(data, width, index):
    return (data >> (width * index)) & ((1 << width) - 1)


def pack_tables(source):
    block_match = re.search(r"private def rowBlocks : Array \(ℕ × ℕ\) := #\[([\s\S]*?)\]\n", source)
    base_match = re.search(r"private def bases : Array ℕ := #\[([\s\S]*?)\]\n", source)
    if block_match is None or base_match is None:
        raise ValueError("expected the two original finite tables")
    blocks = [(int(a, 16), int(b, 16)) for a, b in
              re.findall(r"\((0x[0-9a-f]+),(0x[0-9a-f]+)\)", block_match[1])]
    bases = [int(word, 16) for word in re.findall(r"0x[0-9a-f]+", base_match[1])]
    if not blocks or not bases:
        raise ValueError("empty finite graph table")
    size_width = max(1, max(a.bit_length() for a, _ in blocks))
    base_width = max(1, max(value.bit_length() for value in bases))
    offsets = [0]
    for _, word in blocks:
        offsets.append(offsets[-1] + max(1, word.bit_length()))
    offset_width = max(1, offsets[-1].bit_length())
    sizes = packed_fixed([a for a, _ in blocks], size_width)
    indices = packed_fixed(offsets, offset_width)
    base_data = packed_fixed(bases, base_width)
    data = 0
    for index, (_, word) in enumerate(blocks):
        data |= word << offsets[index]

    def unpack(index):
        start = fixed_at(indices, offset_width, index)
        end = fixed_at(indices, offset_width, index + 1)
        count = max(0, end - start)
        return fixed_at(sizes, size_width, index), (data >> start) & ((1 << count) - 1)

    if [unpack(index) for index in range(len(blocks))] != blocks:
        raise ValueError("packed row blocks differ from the original certificate")
    if [fixed_at(base_data, base_width, index) for index in range(len(bases))] != bases:
        raise ValueError("packed base masks differ from the original certificate")
    for index in (len(blocks), len(blocks) + 1, 2 * len(blocks)):
        if unpack(index) != (0, 0):
            raise ValueError("packed table has an incorrect default value")

    tables = (
        f"private def blockSizes : ℕ := {hex(sizes)}\n\n"
        f"private def blockOffsets : ℕ := {hex(indices)}\n\n"
        f"private def blockData : ℕ := {hex(data)}\n\n"
        "private def rowBlock (i : ℕ) : ℕ × ℕ :=\n"
        f"  let first := (blockOffsets >>> ({offset_width}*i)) % {hex(1 << offset_width)}\n"
        f"  let next := (blockOffsets >>> ({offset_width}*(i+1))) % {hex(1 << offset_width)}\n"
        f"  ((blockSizes >>> ({size_width}*i)) % {hex(1 << size_width)},\n"
        "    (blockData >>> first) % (2^(next-first)))\n"
    )
    base_table = (
        f"private def baseData : ℕ := {hex(base_data)}\n\n"
        "private def base (i : ℕ) : ℕ :=\n"
        f"  (baseData >>> ({base_width}*i)) % {hex(1 << base_width)}\n"
    )
    result = source.replace(block_match[0], tables, 1).replace(base_match[0], base_table, 1)
    access = (
        "  let block := rowBlocks[i/16]?.getD (0,0)\n"
        "  subsetRowFields 21 (bases[i/32]?.getD 0) (finiteRowWord block (i%16))"
    )
    if access not in result:
        raise ValueError("original table access changed")
    result = result.replace(access,
        "  let block := rowBlock (i/16)\n"
        "  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))", 1)
    receipt = {
        "blocks": len(blocks), "bases": len(bases), "size_width": size_width,
        "offset_width": offset_width, "base_width": base_width,
        "data_bits": offsets[-1], "exact_table_values_verified": True,
    }
    return result, receipt


def without_comments(source):
    return re.sub(r"--.*$", "", re.sub(r"/-[\s\S]*?-/", "", source), flags=re.M)


def normalized(source):
    return re.sub(r"\s", "", re.sub(r"^open .*$", "", without_comments(source), flags=re.M))


def declarations(source):
    blocks = re.findall(
        r"(?ms)^namespace Erdos64BoundedCycles\n(.*?)^end Erdos64BoundedCycles\n", source)
    body = without_comments("\n".join(blocks))
    starts = list(re.finditer(
        r"(?m)^(?:(?:private|protected|noncomputable|partial) )?"
        r"(?:theorem|def|abbrev|structure|inductive) ([\w.]+)", body))
    result = {}
    for index, match in enumerate(starts):
        name = match[1]
        if name in result:
            raise ValueError("duplicate generic declaration " + name)
        stop = starts[index + 1].start() if index + 1 < len(starts) else len(body)
        result[name] = body[match.start():stop].strip()
    return result


def build(worker, output):
    expected = json.loads((worker / "checker/packed-tables.json").read_bytes())
    baseline = json.loads((worker / "checker/paired-packet.json").read_bytes())
    with TemporaryDirectory() as directory:
        temporary = Path(directory)
        build_paired(worker, temporary)
        originals = {
            item["role"]: (temporary / item["path"]).read_text(encoding="utf-8")
            for item in baseline["files"]
        }
    boundary = "namespace Erdos64BoundedCycles.LocalDistance"
    far = originals["distance six or greater"]
    prefix = far[:far.index(boundary)]
    common = declarations(prefix)
    for distance in range(2, 6):
        own = originals[f"distance {distance}"]
        own_prefix = own[:own.index(boundary)]
        for name, declaration in declarations(own_prefix).items():
            if name == "missing_neighbor":
                if normalized(declaration) not in normalized(originals["original problem"]):
                    raise ValueError("the shared missing-neighbor theorem changed")
            elif name not in {"sharedAutomaticResidual", "sharedAutomaticActions"}:
                if name not in common or normalized(declaration) != normalized(common[name]):
                    raise ValueError("generic graph declaration differs: " + name)

    auto_source = originals["distance 4"]
    automatic = declarations(auto_source[:auto_source.index(boundary)])
    auto = "\n\n".join(automatic[name] for name in
                      ("sharedAutomaticResidual", "sharedAutomaticActions"))
    root = originals["original problem"]
    imports = re.findall(r"^import .+$", root, flags=re.M)
    extra = [line for line in re.findall(r"^import Mathlib\..+$", prefix, flags=re.M)
             if line not in imports]
    start = root.index("namespace ")
    body = prefix[prefix.index("namespace Erdos64BoundedCycles\n"):]
    shared_root = (
        root[:start].rstrip() + "\n" + "\n".join(extra) + "\n\n" + root[start:].rstrip()
        + "\n\n" + body.rstrip() + "\n\nnamespace Erdos64BoundedCycles\n\n"
        + "open SimpleGraph\n\n" + auto + "\n\nend Erdos64BoundedCycles\n"
    )
    sources = {
        "original problem": shared_root,
        "distance five or greater": originals["distance five or greater"],
    }
    receipts = []
    for distance in range(2, 7):
        role = f"distance {distance}" if distance < 6 else "distance six or greater"
        original = originals[role]
        result = original.split("\n")[0] + "\n\n" + original[original.index(boundary):]
        for case in ([distance] if distance < 6 else range(6, 10)):
            result, receipt = pack_tables(result)
            receipts.append({"distance": case, **receipt})
        sources[role] = result
    computed = []
    for entry in expected["files"]:
        source = sources[entry["role"]].encode()
        digest = hashlib.sha256(source).hexdigest()
        if len(source) > 512 * 1024 or len(source) != entry["bytes"] or digest != entry["sha256"]:
            raise ValueError("packed source digest mismatch: " + entry["path"])
        target = output / entry["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source)
        computed.append({key: entry[key] for key in ("path", "role", "bytes", "sha256")})
    if receipts != expected["table_replay"]:
        raise ValueError("the packed table coverage changed")
    return {"files": computed, "table_replay": receipts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.worker.resolve(), args.output.resolve()), indent=2))
