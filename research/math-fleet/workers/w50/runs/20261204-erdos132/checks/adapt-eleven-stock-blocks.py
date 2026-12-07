"""Generate direct physical leaf proofs and compatible replacements for the original block modules."""
from pathlib import Path
import re

from generate_exceptional_stock_blocks import emit

def adapt_existing(original, destination):
    """Write a source-compatible block module using the stock proofs for Gram leaves."""
    root = original.stem.removeprefix("ExceptionalBlocks")
    source = original.read_text()
    lines = [line for line in source.splitlines() if not line.startswith("import ExceptionalGram")]
    lines.insert(0, "import ExceptionalStockBlocks" + root)
    revised = "\n".join(lines) + "\n"

    def proof(match):
        leaf, raw, terminal = match.groups()
        if raw != terminal:
            raise ValueError(f"Unmatched Gram IDs in fit{leaf}")
        return f"exact Erdos132.FieldTables.Exceptional.Leaves.Stock.rejects{leaf} ctx f actual"

    syntax = r"exact gram_forbids ctx f actual fit(\d+) raw(\d+) rfl \(by decide\) gram(\d+)"
    revised, count = re.subn(syntax, proof, revised)
    assert count == source.count("exact gram_forbids ")
    assert revised.count("exact main_forbids ") == source.count("exact main_forbids ")
    destination.write_text(revised)
    return count


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--adapt-existing", action="store_true",
                        help="emit the original Blocked declarations using the new direct physical proofs")
    args = parser.parse_args()
    emit(args.packet, args.output)
    if args.adapt_existing:
        directory = args.packet / "certificates/eleven-core/exceptional-lean"
        count = sum(adapt_existing(path, args.output / path.name)
                    for path in sorted(directory.glob("ExceptionalBlocks*.lean")))
        assert count == 433
