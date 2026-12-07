"""Read the exact W101 census from two tracked files without historical Git objects."""
import gzip
import hashlib
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCHIVE = (HERE.parent / "n51-diagonal-results" / "47542798706"
           / "joined-catalogue.zip")
SUPPLEMENT = HERE / "joined-census-supplement.uleb"


def decode(data):
    acc = value = shift = 0
    for byte in data:
        value |= (byte & 127) << shift
        if byte & 128:
            shift += 7
            continue
        if not value:
            raise ValueError("non-positive inventory delta")
        acc += value
        yield acc
        value = shift = 0
    if shift:
        raise ValueError("truncated inventory delta")


def encode(items):
    previous = 0
    output = bytearray()
    for mask in sorted(items):
        delta = mask - previous
        if delta <= 0:
            raise ValueError("duplicate or unordered mask")
        previous = mask
        while delta >= 128:
            output.append(128 | (delta & 127))
            delta >>= 7
        output.append(delta)
    return output


def read_masks(archive=ARCHIVE, supplement=SUPPLEMENT):
    with zipfile.ZipFile(archive) as data:
        initial = set(decode(gzip.decompress(data.read("combined.delta.gz"))))
    if len(initial) != 1047721:
        raise ValueError("initial catalogue count mismatch")
    more = set(decode(Path(supplement).read_bytes()))
    if len(more) != 404868 or not initial.isdisjoint(more):
        raise ValueError("supplement coverage mismatch")
    joined = initial | more
    digest = hashlib.sha256(encode(joined)).hexdigest()
    if digest != "9ece7bc769c05f9e0c86de50e3b1214a15003acd5c57e3188ce25d70a79df4cd":
        raise ValueError("joined catalogue SHA-256 mismatch")
    return joined


if __name__ == "__main__":
    print(len(read_masks()))
