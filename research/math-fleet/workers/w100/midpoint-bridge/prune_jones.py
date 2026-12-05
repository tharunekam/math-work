"""Remove unreferenced named declarations using kernel-reported source ranges.

Run against the pinned JD Jones repository. The resulting overlay must be
recompiled on the selected Lean/Mathlib version before measuring a verified
form. Keep structures, instances, anonymous commands, and all overlapping
ranges that contain or touch a reachable constant. Never modify source inputs.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re


def prune(source, ranges, output):
    ranges_by_module = defaultdict(list)
    for line in ranges.read_text().splitlines():
        row = json.loads(line)
        module = row["module"]
        if not re.fullmatch(r"EuclideanMidpointRigidity(?:\.[A-Za-z0-9_]+)+", module):
            raise ValueError(f"Unexpected source module: {module!r}")
        ranges_by_module[module].append(row)
    if not ranges_by_module:
        raise ValueError("Expected the kernel range index for the Jones source")
    receipt = []
    declaration = re.compile(
        r"(?:@\[[^\]\n]*\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*"
        r"(?:theorem|lemma|def|abbrev)\s+")
    def named_command(text):
        # Lean source ranges may start at the declaration's doc comment.
        while text.startswith('/--'):
            depth = 1
            pos = 3
            while pos < len(text) and depth:
                if text.startswith('/-', pos):
                    depth += 1
                    pos += 2
                elif text.startswith('-/', pos):
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
            if depth:
                return False
            text = text[pos:].lstrip()
        return declaration.match(text) is not None

    conditional = re.compile(r"(?:\b(?:in|then|else|where|do)|:=)\s*$")
    for filename in sorted((source / "EuclideanMidpointRigidity").glob("*.lean")):
        relative = filename.relative_to(source)
        module = str(relative.with_suffix("")).replace("/", ".")
        content = filename.read_bytes().decode()
        lines = content.splitlines(keepends=True)
        starts = [0]
        for line in lines:
            starts.append(starts[-1] + len(line))

        def offset(pos):
            # Lean's Position.line starts at one, column counts Unicode scalars.
            line = pos["line"] - 1
            col = pos["column"]
            if not 0 <= line < len(lines) or not 0 <= col <= len(lines[line].rstrip("\r\n")):
                raise ValueError(f"Invalid Lean source range {pos} in {module}")
            return starts[line] + col

        intervals = []
        for row in ranges_by_module.get(module, []):
            a, b = row["range"]
            intervals.append((offset(a), offset(b), row["reachable"]))
        groups = []
        for begin, end, required in sorted(intervals):
            if groups and begin < groups[-1][1]:
                groups[-1][1] = max(groups[-1][1], end)
                groups[-1][2] |= required
            else:
                groups.append([begin, end, required])
        removed = []
        for a, b, required in groups:
            prefix = content[:a]
            line_start = prefix.rfind("\n") + 1
            if required or prefix[line_start:].strip() or not named_command(content[a:b]):
                continue
            # A scoped option, an omit/include, an attribute or a dependent
            # preceding command can require this declaration syntactically.
            previous = prefix.rstrip().splitlines()[-1] if prefix.strip() else ""
            if conditional.search(previous) or previous.lstrip().startswith("@["):
                continue
            rest = content[b:content.find("\n", b) if "\n" in content[b:] else len(content)]
            if rest.strip() and not rest.lstrip().startswith("--"):
                continue
            removed.append((a,b))
        parts = []
        last = 0
        for a,b in removed:
            parts.append(content[last:a])
            last = b
        parts.append(content[last:])
        result = "".join(parts)
        dst = output / relative
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(result)
        receipt.append({"module":module, "original_bytes":len(content.encode()),
                        "result_bytes":len(result.encode()), "removed_ranges":len(removed),
                        "source_sha256": hashlib.sha256(content.encode()).hexdigest(),
                        "result_sha256": hashlib.sha256(result.encode()).hexdigest()})
    (output / "LICENSE").write_bytes((source / "LICENSE").read_bytes())
    (output / "pruning.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("Removed",sum(r["removed_ranges"] for r in receipt),"source commands.")
    print("Source bytes",sum(r["original_bytes"] for r in receipt),
          "pruned candidate bytes",sum(r["result_bytes"] for r in receipt))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("ranges",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    prune(args.source, args.ranges, args.output)
