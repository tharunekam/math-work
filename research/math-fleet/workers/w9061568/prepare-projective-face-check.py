"""Reconstruct an audited projective chamber comparison input byte for byte."""
import argparse
import hashlib
import json
import sys
from pathlib import Path


def sha256(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verified_text(path, expected):
    text = path.read_bytes().decode("utf-8")
    if sha256(text) != expected:
        raise SystemExit(f"Hash mismatch: {path}")
    return text


def select_lines(text, ranges):
    lines = text.split("\n")
    return "\n\n".join("\n".join(lines[start - 1:end]) for start, end in ranges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    receipt = json.loads(args.receipt.read_text())
    upstream = receipt["upstream"]
    original = verified_text(args.upstream, upstream["sha256"])
    result = (upstream["header"] + select_lines(original, upstream["line_ranges_inclusive"])
              + upstream["footer"])
    for part in receipt["source_chain"]:
        source = verified_text(args.receipt.parent / part["path"], part["sha256"])
        if "line_ranges_inclusive" in part:
            source = select_lines(source, part["line_ranges_inclusive"]) + part.get("footer", "")
        else:
            prefix = part["remove_prefix"]
            if not source.startswith(prefix):
                raise SystemExit(f"Import prefix mismatch: {part['path']}")
            source = source[len(prefix):]
        result += "\n" + source
    result += "\n" + "\n".join("#print axioms " + name for name in receipt["axiom_queries"]) + "\n"
    if sha256(result) != receipt["checker_input_sha256"]:
        raise SystemExit("Reconstructed input differs from the audited input.")
    sys.stdout.buffer.write(result.encode("utf-8"))


if __name__ == "__main__":
    main()
