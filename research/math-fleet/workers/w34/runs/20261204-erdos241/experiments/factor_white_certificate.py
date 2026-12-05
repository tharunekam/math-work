"""Factor two existing kernel-proof trees without recomputing numerical certificates."""
import argparse
import hashlib
import re
from pathlib import Path


SOURCE_SHA256 = "6d7fcb5265346960233c1f45cc2a079d99cd30c84a77619d32674c7d2496e2ad"
PREFIX = ("namespace OMA.White241\n\nset_option maxRecDepth 20000 in\n"
          "set_option maxHeartbeats 8000000 in\ntheorem checked_angles")
JOIN = re.compile(r"\((tests|span)_join \(a:=(\d+)\) \(n:=(\d+)\) \(m:=(\d+)\)"
                  r"(?: \(b:=(\d+)\) \(c:=(\d+)\))?")


def closing_parenthesis(source, start):
    depth = 0
    for index in range(start, len(source)):
        depth += (source[index] == "(") - (source[index] == ")")
        if depth == 0:
            return index + 1
    raise ValueError("Unterminated proof tree")


def factor(source_bytes):
    if hashlib.sha256(source_bytes).hexdigest() != SOURCE_SHA256:
        raise ValueError("Unexpected upstream White source")
    source = source_bytes.decode("utf-8")
    start = source.index(PREFIX)
    tail = source[start:]
    outputs = {"W34WhiteFoundation": source[:start]}
    records, terms = [], []
    for head in JOIN.finditer(tail):
        kind, a, n, m, b, c = head.groups()
        a, size = int(a), int(n) + int(m)
        if size not in (1023, 1024):
            continue
        end = closing_parenthesis(tail, head.start())
        proof = tail[head.start():end]
        if proof.count("(by decide +kernel)") != 16:
            raise ValueError("A numerical shard does not contain sixteen original leaves")
        number = (a - (kind == "span")) // 1024
        module = f"W34WhitePart{number:02d}"
        proposition = (f"tests {a} {size} = true" if kind == "tests"
                       else f"span {a} {size} = {int(b) + int(c)}")
        name = f"{kind}_{number:02d}"
        if module not in outputs:
            outputs[module] = ("import W34WhiteFoundation\n\nnamespace W34WhiteShards\n"
                               "open OMA.White241\n\n")
        outputs[module] += ("set_option maxRecDepth 20000 in\n"
                            "set_option maxHeartbeats 8000000 in\n"
                            f"theorem {name} : {proposition} :=\n  {proof}\n\n")
        reference = "W34WhiteShards." + name
        terms.append((head.start(), end, reference, proof))
        records.append((kind, number, a, size, name))
    for kind in ("tests", "span"):
        rows = [r for r in records if r[0] == kind]
        if len(rows) != 16 or [r[1] for r in rows] != list(range(16)):
            raise ValueError("Incomplete or duplicated shard coverage")
        offset = int(kind == "span")
        for i, row in enumerate(rows):
            expected = 1023 if i == 15 and offset else 1024
            if row[2:4] != (offset + i*1024, expected):
                raise ValueError("A shard covers the wrong integer range")
    reassembled = tail
    for begin, end, ref, proof in reversed(terms):
        reassembled = reassembled[:begin] + ref + reassembled[end:]
    restored = reassembled
    for _, _, ref, proof in terms:
        if restored.count(ref) != 1:
            raise ValueError("Lost a theorem reference")
        restored = restored.replace(ref, proof)
    if outputs["W34WhiteFoundation"] + restored != source:
        raise ValueError("Source reassembly failed")
    modules = [f"W34WhitePart{i:02d}" for i in range(16)]
    for module in modules:
        outputs[module] += "end W34WhiteShards\n"
    # The aggregate exports precisely the same public endpoint theorem names.
    outputs["W34WhiteFactored"] = "".join(f"import {m}\n" for m in modules) + "\n" + reassembled
    return outputs, records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path)
    arguments = parser.parse_args()
    files, rows = factor(arguments.source.read_bytes())
    if arguments.output:
        arguments.output.mkdir(exist_ok=True, parents=True)
    for name, body in files.items():
        data = body.encode("utf-8")
        if arguments.output:
            (arguments.output / (name + ".lean")).write_bytes(data)
        print(name, len(data), hashlib.sha256(data).hexdigest())
    print(f"Reassembled full original exactly; {len(rows)} subtrees, 512 original kernel leaves.")
