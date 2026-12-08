"""Check the core equivalence theorem includes the actual two graph assignment algorithms."""
from hashlib import sha256
from pathlib import Path
import argparse

parser = argparse.ArgumentParser()
parser.add_argument("original", type=Path)
parser.add_argument("cached", type=Path)
args = parser.parse_args()
directory = Path(__file__).resolve().parent
checker = (directory / "AssignWidth.lean").read_text()
counter = (directory / "CountDelete.lean").read_text()

def part(source, start, stop):
    begin = source.index(start)
    return source[begin:source.index(stop, begin)]

def pinned(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected input {path}")
    return data.decode()

original = pinned(args.original, "ee798cc234ec461bfe616ca862c34eaa2f72d8f18671c373562e0c6093d3e89e")
cached = pinned(args.cached, "a909112ba30e94b325fe842aaba85354e9ecd9c363a6ebe5c145ca07ec0daf60")
for name, source in [("Original", original), ("Cached", cached)]:
    local = part(checker, "namespace " + name, "end " + name)
    blocks = [
        ("structure SmallGraph where", "def countBits :", checker),
        ("def SmallGraph.degrees ", "structure Domain where", checker),
        ("private def nthBit ", "def assignMap ", checker),
        ("structure Domain where", "private def nthBit ", local),
        ("def assignMap ", "def successors ", local),
        ("def countBits :", "def SmallGraph.degrees ", counter),
    ]
    for start, stop, context in blocks:
        if part(source, start, stop).strip() not in context:
            raise ValueError(f"{name} changes {start}")
print("Verified exact declarations for both archive fingerprints, including domain initialization, narrower, nthBit, assignMap, and imageWord.")
