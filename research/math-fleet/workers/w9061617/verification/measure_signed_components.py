"""Measure the four immutable W843 signed-lineage certificates in a clean-fork checkout."""
import argparse
import hashlib
import json
from pathlib import Path

BLOBS = [
    "3818e521f3020643138b22193a0210face07fe30",
    "1d07b183165b2eea4a24f12d8e2353ec90e48775",
    "0bd838f93913b711aeafb071827763229acdb325",
    "32548b70f6d43840966d134c91b5f1ae5d2d7e27",
]

def normalize_lines(source):
    """Drop Lean's nested comments, line comments and whitespace; retain quoted strings."""
    lines, current = [], []
    depth, string, escaped, line_comment = 0, False, False, False
    i = 0
    while i < len(source):
        c, pair = source[i], source[i:i+2]
        i += 1
        if c == "\n":
            if current:
                lines.append("".join(current))
            current = []
            line_comment = False
        elif line_comment:
            continue
        elif depth:
            if pair == "/-":
                depth += 1
                i += 1
            elif pair == "-/":
                depth -= 1
                i += 1
        elif string:
            if not c.isspace():
                current.append(c)
            if escaped:
                escaped = False
            elif c == "\\":
                escaped = True
            elif c == '"':
                string = False
        elif pair == "--":
            line_comment = True
            i += 1
        elif pair == "/-":
            depth = 1
            i += 1
        elif not c.isspace():
            current.append(c)
            if c == '"':
                string = True
    if current:
        lines.append("".join(current))
    assert not depth and not string, "Unexpected unbalanced source lexeme"
    return lines

def size(lines):
    return sum(len(line.encode("utf-8")) for line in lines)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("fork", type=Path)
    args = parser.parse_args()
    raw_sizes, per = [], []
    prefix = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.H"
    for i, expected in enumerate(BLOBS, 1):
        raw = (args.fork / "proofs" / (prefix + str(i) + ".lean")).read_bytes()
        header = b"blob " + str(len(raw)).encode("ascii") + b"\0"
        assert hashlib.sha1(header + raw).hexdigest() == expected
        raw_sizes.append(len(raw))
        per.append(normalize_lines(raw.decode("utf-8")))
    distinct = set().union(*per)
    measured = {
        "bytes": raw_sizes,
        "stripped_bytes": [size(lines) for lines in per],
        "nonempty_lines": list(map(len, per)),
        "unique_normalized_lines": len(distinct),
        "unique_normalized_line_bytes": size(distinct),
        "unique_normalized_H2_H3_bytes": size(set(per[1]) | set(per[2])),
        "unique_normalized_H1_H4_bytes": size(set(per[0]) | set(per[3])),
    }
    print(json.dumps(measured, indent=2))
    assert measured["unique_normalized_line_bytes"] == 767708

if __name__ == "__main__":
    main()
