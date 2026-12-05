"""Use a single forward pass with newest-first local clauses in a W140 block certificate."""
from pathlib import Path
import argparse


def stream(source, kernel):
    begin = source.index('namespace W140Blocks\n')
    end = source.index('end W140Blocks\n', begin) + len('end W140Blocks\n')
    return source[:begin] + kernel + source[end:]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    kernel = (Path(__file__).parent / 'StreamBlocks.lean.in').read_text()
    args.output.write_text(stream(args.source.read_text(), kernel))
