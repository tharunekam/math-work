"""Compact reachable growth instructions and check every translated root, opcode and child."""
from argparse import ArgumentParser
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re

from geodesic_surplus import encoded_column, field
from pack_retained_blocks import constant, direct_table, rows


@dataclass(frozen=True)
class Group:
    number: int
    start: int
    tag: int
    children: int


@dataclass(frozen=True)
class Instruction:
    group: int
    tag: int
    fields: int
    children: tuple


def read_bank(source):
    dispatch = source.split("private def growthWord (", 1)[1].split("private def before :", 1)[0]
    total, = re.findall(r"if i = 0 ∨ (\d+) ≤ i", dispatch)
    child_width, = re.findall(r"unpackChildren k \(bits >>> (\d+)\)", source)
    groups = []
    for line in dispatch.splitlines():
        if "growthGroup" not in line:
            continue
        number, start = re.search(r"growthGroup(\d+) \(i-(\d+)\)", line).groups()
        tag = int(re.search(r"\* 8 \+ (\d+)", line).group(1))
        child_count = re.search(r"unpackChildren (\d+)", line)
        groups.append(Group(int(number), int(start), tag, int(child_count[1]) if child_count else 0))
    if [g.number for g in groups] != list(range(len(groups))) or groups[0].start != 1:
        raise ValueError("unrecognized original dispatch table")
    total, child_width = int(total), int(child_width)
    nodes = [None] * total
    for k, group in enumerate(groups):
        end = groups[k + 1].start if k + 1 < len(groups) else total
        lookup = encoded_column(source, f"growthGroup{k}")
        for address in range(group.start, end):
            raw = lookup(address - group.start)
            if group.tag in (0, 2):
                data, children = raw, ()
            elif group.tag in (3, 4):
                shift = 10 if group.tag == 3 else 5
                data, children = field(raw, 0, shift), (raw >> shift,)
            elif group.tag in (5, 6):
                data = field(raw, 0, 27)
                children = tuple(field(raw, 27 + j * child_width, child_width)
                                 for j in range(group.children))
                if (data >> 5).bit_count() != len(children):
                    raise ValueError("variable arity differs from the instruction mask")
            else:
                raise ValueError("unrecognized growth opcode")
            if not all(0 < child < total for child in children):
                raise ValueError("instruction child outside the original bank")
            nodes[address] = Instruction(k, group.tag, data, children)
    return groups, nodes, child_width


def rows_of_addresses(source, plan):
    outer, first_row, guard, first_guard, word = [encoded_column(source, k) for k in
        ("groupPresence", "firstGuardRow", "guardPresence", "firstGuard", "guardWord")]
    live = {i for low, high in plan["live_ranges"] for i in range(low, high + 1)}
    live.difference_update(witness["row"] for witness in plan["witnesses"])
    output = []
    for i in range(plan["source_rows"]):
        group, bit = divmod(i, 32)
        mask = outer(group)
        active = i in live and (mask & (1 << bit))
        row = first_row(group) + field(mask, 0, bit).bit_count()
        neighbors = guard(row) if active else 0
        output.append([word(first_guard(row) + field(neighbors, 0, j).bit_count())
                       if neighbors & (1 << j) else 0 for j in range(22)])
    return output


def column(name, values, fixed_width=None):
    width = fixed_width or max(1, max(values).bit_length())
    packed = 0
    for value in reversed(values):
        if not 0 <= value < 1 << width:
            raise ValueError("source column exceeded its allotted width")
        packed = (packed << width) | value
    if any(field(packed, i * width, width) != value for i, value in enumerate(values)):
        raise ValueError("column round-trip failed")
    return (f"private def {name}Data : ℕ := {constant(packed)}\n\n"
            f"private def {name} (i : ℕ) : ℕ :=\n"
            f"  ({name}Data >>> ({width}*i)) &&& {(1 << width)-1}\n\n")


def emit_dispatch(groups, starts, counts, total):
    active = [g for g in groups if counts[g.number]]
    def tree(low, high, level):
        pad = " " * level
        if low + 1 == high:
            g = active[low]
            look = f"growthGroup{g.number} (i-{starts[g.number]})"
            if g.children:
                look = (f"(let z := {look}; (z &&& 134217727) ||| "
                        f"(unpackChildren {g.children} (z >>> 27) <<< 27))")
            return pad + f"({look}) * 8 + {g.tag}"
        middle = (low + high) // 2
        return (pad + f"if i < {starts[active[middle].number]} then\n"
                + tree(low, middle, level + 2) + "\n" + pad + "else\n"
                + tree(middle, high, level + 2))
    return (f"private def growthWord (i : ℕ) : ℕ :=\n  if i = 0 ∨ {total} ≤ i then 7 else\n"
            + tree(0, len(active), 4) + "\n\n")


def compact(source, plan):
    groups, nodes, old_width = read_bank(source)
    addresses = rows_of_addresses(source, plan)
    roots = {address for row in addresses for address in row if address}
    keep = set()
    todo = list(roots)
    while todo:
        address = todo.pop()
        if address not in keep:
            keep.add(address)
            todo.extend(nodes[address].children)
    translate = {0: 0, **{old: i for i, old in enumerate(sorted(keep), start=1)}}
    width = (len(translate) - 1).bit_length()
    bank = [[] for _ in groups]
    starts = []
    for group in groups:
        starts.append(1 + sum(map(len, bank)))
        stop = groups[group.number+1].start if group.number+1 < len(groups) else len(nodes)
        for old in range(group.start, stop):
            if old not in keep:
                continue
            node = nodes[old]
            raw = node.fields
            for j, child in enumerate(node.children):
                shift = 10 if node.tag == 3 else 5 if node.tag == 4 else 27 + j * width
                raw |= translate[child] << shift
            if starts[-1] + len(bank[group.number]) != translate[old]:
                raise ValueError("instruction changed groups")
            bank[group.number].append(raw)
    outer, first_row, guard, first_guard, words = [], [], [], [], []
    for i, row in enumerate(addresses):
        group, bit = divmod(i, 32)
        if not bit:
            outer.append(0)
            first_row.append(len(guard))
        mask = sum(1 << j for j, address in enumerate(row) if address)
        if mask:
            outer[group] |= 1 << bit
            guard.append(mask)
            first_guard.append(len(words))
            words.extend(translate[address] for address in row if address)
    for i, row in enumerate(addresses):
        group, bit = divmod(i, 32)
        mask = outer[group]
        index = first_row[group] + field(mask, 0, bit).bit_count()
        neighbors = guard[index] if mask & (1 << bit) else 0
        for j, original in enumerate(row):
            current = (words[first_guard[index] + field(neighbors, 0, j).bit_count()]
                       if neighbors & (1 << j) else 0)
            if current != translate[original]:
                raise ValueError("root address changed")
    data = (column("groupPresence", outer, 32) + column("firstGuardRow", first_row)
            + column("guardPresence", guard, 21) + column("firstGuard", first_guard)
            + column("guardWord", words, width))
    data += ("private def unpackChildren : ℕ → ℕ → ℕ\n  | 0,_ => 0\n"
             f"  | k+1,bits => (bits &&& {(1 << width)-1}) ||| (unpackChildren k (bits >>> {width}) <<< 20)\n\n")
    for g, values in enumerate(bank):
        if values:
            data += column(f"growthGroup{g}", values)
    data += emit_dispatch(groups, starts, list(map(len, bank)), len(translate))
    begin = source.index("private def groupPresenceData :")
    end = source.index("private def before :", begin)
    updated = source[:begin] + data + source[end:]
    # Decode the emitted Lean definitions again. This catches dispatch-boundary
    # errors as well as stale fields or references in the compact data.
    _, actual, actual_width = read_bank(updated)
    if actual_width != width or len(actual) != len(translate):
        raise ValueError("emitted instruction bank has the wrong dimensions")
    for old in keep:
        previous, current = nodes[old], actual[translate[old]]
        if (current.tag != previous.tag or current.fields != previous.fields
                or current.children != tuple(translate[c] for c in previous.children)):
            raise ValueError("emitted instruction changes a test or an outgoing edge")
    if rows_of_addresses(updated, plan) != [[translate[c] for c in row] for row in addresses]:
        raise ValueError("emitted root table does not match its certificate")
    retained_links = sum(len(nodes[i].children) for i in keep)
    stats = {"distance":plan["registered_distance"], "old":len(nodes)-1, "referencedRoots":len(roots),
             "kept":len(keep), "old_edges":sum(len(n.children) for n in nodes if n),
             "kept_edges":retained_links, "bitsOld":old_width, "bitsNew":width,
             "checkedAddresses":22*len(addresses), "activeEntries":len(words), "checkedChildLinks":retained_links,
             "bankBytesOriginal":len(source[begin:end].encode()), "bankBytes":len(data.encode()),
             "sourceBytes":len(updated.encode())}
    return updated, stats


def run(worker, output=None):
    results = []
    for d in range(2, 7):
        path = f"checker/near-reversals/distance-{d}.json" if d < 6 else "checker/distance-six-reversed-copies.json"
        plan = json.loads((worker / path).read_bytes())
        source_path = "corrected-packet/" + plan["target"]
        sha = plan["sha256"]
        if d == 6:
            row, = json.loads((worker / "checker/reversed-six-clean.json").read_bytes())["targets"]
            source_path, sha = row["source"], row["sha256"]
        raw = (worker / source_path).read_bytes()
        if hashlib.sha256(raw).hexdigest() != sha:
            raise ValueError("registered source changed")
        source = raw.decode()
        _, blocks, _, _ = rows(source, plan)
        start, end = source.index("private def blockLengthData"), source.index("private def baseData")
        prepared = source[:start] + direct_table(blocks) + source[end:]
        revised, stats = compact(prepared, plan)
        results.append(stats)
        if d == 6 and output:
            output.mkdir(parents=True, exist_ok=True)
            (output / Path(plan["target"]).name).write_bytes(revised.encode())
    if results != json.loads((worker / "checker/growth-bank-sizes.json").read_bytes()):
        raise ValueError("bank differs from the independently verified census")
    return results


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("worker", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.worker.resolve(), args.output), indent=2))
