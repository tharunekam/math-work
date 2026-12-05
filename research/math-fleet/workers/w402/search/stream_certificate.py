"""Verify a compressed marked certificate row by row with bounded parsing memory."""
from array import array
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

from audit_geodesic import inspect_certificate


class Reader:
    """Parse the canonical JSON encoding emitted by chunked_search.emit_archive."""
    def __init__(self, source):
        self.source = source
        self.buf = source.read(4096)
        head, found, self.buf = self.buf.partition('"rows":[')
        if not found or not head.endswith(","):
            raise ValueError("missing named-certificate header")
        self.header = json.loads(head[:-1] + "}")
        self.decoder = json.JSONDecoder()
        self.first = True

    def fill(self):
        text = self.source.read(32768)
        if not text:
            raise ValueError("truncated certificate")
        self.buf += text

    def __iter__(self):
        while True:
            while not self.buf:
                self.fill()
            if self.buf[0] == "]":
                if (self.buf + self.source.read()).strip() != "]}":
                    raise ValueError("trailing certificate data")
                return
            if not self.first:
                if self.buf[0] != ",":
                    raise ValueError("missing row separator")
                self.buf = self.buf[1:]
            self.first = False
            while True:
                try:
                    item, end = self.decoder.raw_decode(self.buf)
                    break
                except json.JSONDecodeError:
                    if len(self.buf) > 65536:
                        raise ValueError("invalid or oversized graph row")
                    self.fill()
            self.buf = self.buf[end:]
            yield item


class CheckedRows:
    def __init__(self, stream):
        self.stream = stream
        self.orders = array("B")
        self.masks = []

    def __len__(self):
        return len(self.orders)

    def __iter__(self):
        if self.orders:
            raise RuntimeError("certificate rows cannot be traversed twice")
        for item in self.stream:
            yield item
            n, edges = item[:2]
            self.orders.append(n)
            self.masks.append(sum(1 << (32*max(u,v) + min(u,v)) for u,v in edges))

    @lru_cache(maxsize=256)
    def metadata(self, i):
        bits = self.masks[i]
        edges = []
        while bits:
            low = bits & -bits
            edges.append(divmod(low.bit_length()-1, 32))
            bits ^= low
        return self.orders[i], edges


def verify_archive(path):
    with gzip.open(path, "rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    with gzip.open(path, "rt", encoding="ascii") as source:
        reader = Reader(source)
        rows = CheckedRows(reader)
        try:
            result = inspect_certificate({**reader.header, "rows": rows})
        finally:
            rows.metadata.cache_clear()
    return {**result, "sha256": digest}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_archive(args.archive), sort_keys=True))
