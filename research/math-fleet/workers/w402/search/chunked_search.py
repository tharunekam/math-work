"""Checkpoint bounded graph searches in independently recoverable compressed chunks."""
import argparse
from array import array
from bisect import bisect_right
from functools import lru_cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import signal

from audit_geodesic import inspect_certificate
from audit_rows import audit
from compact_rows import Compiler
from geodesic_rows import GeodesicCompiler
from marked_rings import RingCompiler, seed_graph
from local_geodesic import LocalCompiler
from row_certificate import additional


class TimeSliceExpired(Exception):
    pass


class EdgeMasks:
    """Store positive edge sets as compact integers between uses."""
    def __init__(self):
        self.bits = []

    def append(self, edges):
        self.bits.append(sum(1 << (32 * u + v) for u, v in edges))

    @lru_cache(maxsize=300)
    def __getitem__(self, index):
        mask = self.bits[index]
        pairs = set()
        while mask:
            bit = mask & -mask
            pairs.add(divmod(bit.bit_length() - 1, 32))
            mask ^= bit
        return frozenset(pairs)


class SavedRows:
    """Hold the bounded working block in memory and read sealed blocks on demand."""
    def __init__(self, directory):
        self.directory = directory
        self.pending = []
        self.starts = []
        self.orders = array('B')
        self.sequence = 0

    def __len__(self):
        return len(self.orders)

    @lru_cache(maxsize=8)
    def read_part(self, index):
        with gzip.open(self.directory / f"part-{index:07d}.jsonl.gz", "rt") as source:
            return [json.loads(line) for line in source]

    def __getitem__(self, index):
        if index < 0:
            index += len(self)
        if not 0 <= index < len(self):
            raise IndexError(index)
        boundary = len(self) - len(self.pending)
        if index >= boundary:
            return self.pending[index - boundary]
        part = bisect_right(self.starts, index) - 1
        return self.read_part(part)[index - self.starts[part]]

    def restore(self, engine):
        for path in sorted(self.directory.glob("part-*.jsonl.gz")):
            if path.name != f"part-{self.sequence:07d}.jsonl.gz":
                raise ValueError("gap in the checkpoint sequence")
            self.starts.append(len(self))
            for record in self.read_part(self.sequence):
                order, edges = record[:2]
                positive = frozenset(map(tuple, edges))
                engine.needed.append(positive)
                engine.lib.register_row(order, len(self), engine.array(order, positive))
                self.orders.append(order)
            self.sequence += 1

    def append(self, row):
        self.orders.append(row[0])
        self.pending.append(row)
        if len(self.pending) == 256:
            self.flush()

    def flush(self):
        if not self.pending:
            return
        target = self.directory / f"part-{self.sequence:07d}.jsonl.gz"
        temp = target.with_suffix(".tmp")
        with temp.open("wb") as output:
            payload = "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in self.pending).encode()
            output.write(gzip.compress(payload, compresslevel=4, mtime=0))
            output.flush()
            os.fsync(output.fileno())
        os.replace(temp, target)
        self.starts.append(len(self) - len(self.pending))
        self.sequence += 1
        self.pending.clear()
        print(f"Saved {len(self)} completed rows in {self.sequence} chunks.", flush=True)


class ReachableRows:
    """Reindex required rows without materializing their full action lists together."""
    def __init__(self, journal, masks, root):
        self.journal = journal
        self.masks = masks
        root_id = root["row"] if isinstance(root, dict) else root
        live = bytearray(len(journal))
        live[root_id] = 1
        for i in range(root_id, -1, -1):
            if live[i]:
                for action in journal[i][4]:
                    if isinstance(action, int):
                        live[action] = 1
                    elif isinstance(action, dict) and "row" in action:
                        live[action["row"]] = 1
        self.ids = [i for i, included in enumerate(live) if included]
        self.remap = {old: new for new, old in enumerate(self.ids)}
        self.root = self.rename(root)

    def __len__(self):
        return len(self.ids)

    def rename(self, action):
        if isinstance(action, int):
            return self.remap[action]
        if isinstance(action, dict) and "row" in action:
            return {**action, "row": self.remap[action["row"]]}
        return action

    def __getitem__(self, i):
        n, edges, pivot, seen, actions = self.journal[self.ids[i]]
        return [n, edges, pivot, seen, [self.rename(a) for a in actions]]

    def metadata(self, i):
        j = self.ids[i]
        return self.journal.orders[j], self.masks[j]

    def __iter__(self):
        for i in range(len(self)):
            yield self[i]


def emit_archive(out, prefix, rows):
    digest = hashlib.sha256()
    temp = out.with_suffix(".tmp")
    with temp.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as archive:
        def write(data):
            digest.update(data)
            archive.write(data)
        if prefix is None:
            write(b"[")
        else:
            write(json.dumps(prefix, separators=(",", ":")).encode()[:-1] + b',"rows":[')
        for i, row in enumerate(rows):
            if i:
                write(b",")
            write(json.dumps(row, separators=(",", ":")).encode())
        write(b"]\n" if prefix is None else b"]}\n")
    os.replace(temp, out)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("out", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--distance", type=int)
    mode.add_argument("--ring", type=int)
    parser.add_argument("--arc", type=int, default=0)
    parser.add_argument("--ears",type=int)
    parser.add_argument("--near-cubic", action="store_true")
    parser.add_argument("--exact-two", action="store_true")
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--minutes", type=int, default=20)
    args = parser.parse_args()
    if not 3 <= args.order <= 21 or args.minutes <= 0:
        parser.error("the order must be between 3 and 21, with a positive time slice")
    if args.ears is not None:
        if args.distance is None or args.ears < 0 or args.ears >= 1 << args.distance or args.ears & (args.ears << 1):
            parser.error("an ear pattern is a matching of successive shortest-path positions")
        args.near_cubic = True
    if args.near_cubic and args.distance is None:
        parser.error("known cubic neighbors require a geodesic seed")
    if args.ring is not None or args.near_cubic:
        args.exact_two = True
    if args.exact_two and args.distance is None and args.ring is None:
        parser.error("exact-two searches require a geodesic seed")
    if args.distance is not None and not 1 <= args.distance < args.order:
        parser.error("the distance must be positive and below the order bound")
    args.out.mkdir(parents=True, exist_ok=True)
    config = {"order": args.order, "distance": args.distance, "exact_two": args.exact_two, "fast": args.fast}
    if args.ring is not None:
        config.update(longest=args.ring, arc=args.arc)
    if args.near_cubic:
        config["near_cubic"] = True
    if args.ears is not None:
        config["ear_mask"] = args.ears
    config_path = args.out / "config.json"
    if config_path.exists():
        if config != json.loads(config_path.read_bytes()):
            parser.error("the checkpoint belongs to a different search")
    else:
        config_path.write_text(json.dumps(config, indent=2) + "\n")
    if args.ring is not None:
        engine = RingCompiler(args.order, args.ring, args.fast)
        graph = seed_graph(args.ring, args.arc)
    elif args.distance is None:
        engine = Compiler(args.order, embeddings=True, fast=args.fast)
        graph = (0, 0)
    else:
        if args.near_cubic:
            engine = LocalCompiler(args.order, args.distance, args.fast)
        else:
            engine = GeodesicCompiler(args.order, args.distance, args.exact_two, args.fast)
        path = [0, *range(2, args.distance + 1), 1]
        graph = (0,) * len(path)
        for u, v in zip(path, path[1:]):
            graph = additional(graph, u, v)
        if args.ears is not None:
            outside = 0
            for i, vertex in enumerate(path):
                if i == 0 or not (args.ears >> (i-1)) & 1:
                    outside = len(graph)
                    graph += (0,)
                graph = additional(graph,vertex,outside)
    rows = SavedRows(args.out)
    engine.rows = rows
    engine.needed = EdgeMasks()
    engine.row_order = rows.orders.__getitem__
    rows.restore(engine)
    print(f"Starting from {len(rows)} completed checkpoint rows.", flush=True)

    def timeout(_signum, _frame):
        raise TimeSliceExpired()

    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(args.minutes * 60)
    finished = False
    try:
        root = engine.visit(graph)
        finished = True
    except TimeSliceExpired:
        print("The time slice ended; the next run will reuse these completed rows.", flush=True)
    finally:
        signal.alarm(0)
        rows.flush()
    status = {**config, "generated_rows": len(rows), "complete": finished}
    if finished:
        result = ReachableRows(rows, engine.needed, root)
        root = result.root
        if args.distance is None and args.ring is None:
            if isinstance(root, dict):
                assert root["labels"] == [0, 1]
                root = root["row"]
            assert root == len(result) - 1 and result.metadata(root) == (2, frozenset())
            prefix = None
            status.update(audit(result, args.order))
        else:
            scope = {"distance": args.distance} if args.ring is None else {"longest": args.ring, "arc": args.arc}
            if args.near_cubic:
                scope["near_cubic"] = True
            if args.ears is not None:
                scope["ear_mask"] = args.ears
            prefix = {"bound": args.order, **scope, "exact_two": args.exact_two, "root": root}
            status.update(inspect_certificate({**prefix, "rows": result}))
        out = args.out / "certificate.json.gz"
        status["sha256"] = emit_archive(out, prefix, result)
        status["compressed_bytes"] = out.stat().st_size
    (args.out / "status.json").write_text(json.dumps(status, indent=2) + "\n")
    print(json.dumps(status), flush=True)
    return 0 if finished else 2


if __name__ == "__main__":
    raise SystemExit(main())
