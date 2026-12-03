"""Independently validate one supplied H2 witness. This program does not search."""
import argparse
import hashlib
import json
from pathlib import Path


SOURCE_HASHES = {
    "reductions/oeis-a087597.R1.lean":
        "bcc69fad1b6ec1cf7ce35b00098c6cc48e1f6e9f8035032e196a4a8409a8d6e0",
    "proofs/oeis-a087597.R1.H1.lean":
        "d9eb4e771478516b164127a40da09aea1e593a9abcb09ce32db455f4a11fd3d4",
}
LISTS = ("lo", "u", "mid", "v", "hi")
NUMBERS = ("a", "b", "i", "di", "j", "dj")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def from_digits(word):
    value = 0
    for digit in reversed(word):
        value = 10 * value + digit
    return value


def adjacent_difference(value):
    """Compute decimal differences by repeated division of the supplied integer."""
    place = 1
    result = 0
    value, previous = divmod(value, 10)
    while value:
        value, current = divmod(value, 10)
        result += place * abs(current - previous)
        place *= 10
        previous = current
    return result


def check(cert):
    require(set(cert) == set(LISTS + NUMBERS), "unexpected or missing witness fields")
    for field in NUMBERS:
        require(type(cert[field]) is int and cert[field] >= 0, f"{field} must be natural")
    for field in LISTS:
        require(type(cert[field]) is list, f"{field} must be a digit list")
        require(all(type(x) is int and 0 <= x < 10 for x in cert[field]), f"invalid digit in {field}")
    a, b, i, di, j, dj = (cert[key] for key in NUMBERS)
    lo, u, mid, v, hi = (cert[key] for key in LISTS)
    require(a < 10 and b < 10, "boundary digits must be less than ten")
    require(len(u) == len(v), "insertion widths differ")
    require(([b] + hi)[-1] > 0, "most significant digit vanishes")
    require(di > 0 and dj > 0, "both index increments must be positive for the published H2")
    q = 10 ** (len(u) + 1)
    samples = []
    for k, geometric_sum in enumerate((0, 1, 1 + q)):
        word = lo + ([a] + u) * k + [a] + mid + ([b] + v) * k + [b] + hi
        value = from_digits(word)
        output = adjacent_difference(value)
        idx_in = i + di * geometric_sum
        idx_out = j + dj * geometric_sum
        require(2 * value == idx_in * (idx_in + 1), f"input identity fails at k={k}")
        require(2 * output == idx_out * (idx_out + 1), f"output identity fails at k={k}")
        samples.append(dict(k=k, m=value, difference=output, input_index=idx_in, output_index=idx_out))
    return samples


def root_source(cert, source_dir):
    # Only called after a successful independent check. Lean must verify the generated term.
    parts = []
    for path, expected in SOURCE_HASHES.items():
        content = (source_dir / path).read_bytes()
        require(hashlib.sha256(content).hexdigest() == expected, f"source mismatch for {path}")
        parts.append(content.decode("utf-8"))
    reduction, h1 = parts
    header, remainder = reduction.split("\n", 1)
    require(header == "import OMAStatements.S_oeis_a087597", "unexpected root import")
    h1_header, h1 = h1.split("\n", 1)
    require(h1_header == "import OMAReductions.R_oeis_a087597_R1", "unexpected step import")
    h1, _ = h1.split("\ntheorem OMA.solution :", 1)
    attribution = (
        "\n/- The original statement is by @unserus (PR #18022). The interpolation criterion\n"
        "and decimal-word lemmas below are by @YizhiJiao, upstream PR #172849.\n"
        "The finite certificate at the end supplies the missing witness. -/\n"
    )
    terms = [str(cert[key]) for key in (*LISTS, "a", "b")]
    terms += ["by decide", "by decide"]
    terms += [str(cert[key]) for key in ("i", "di", "j", "dj")]
    terms += ["by decide", "by decide", "?_"]
    proof = (
        "\nprivate theorem finiteSeed : OMA.R_oeis_a087597_R1.H2 := by\n"
        "  refine ⟨" + ", ".join(terms) + "⟩\n"
        "  intro k\n"
        "  fin_cases k <;> decide\n\n"
        "theorem OMA.solution : type_of% @OMA.S_oeis_a087597.main := by\n"
        "  exact OMA.R_oeis_a087597_R1.main A087597BlockWords.block_law finiteSeed\n"
    )
    return header + "\n" + attribution + remainder + "\n" + h1 + "\n" + proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--emit-root", type=Path)
    args = parser.parse_args()
    cert = json.loads(args.witness.read_text())
    print(json.dumps(check(cert), indent=2))
    if args.emit_root:
        require(args.source_dir is not None, "--emit-root requires --source-dir")
        source = root_source(cert, args.source_dir)
        with args.emit_root.open("x", encoding="utf-8") as stream:
            stream.write(source)


if __name__ == "__main__":
    main()
