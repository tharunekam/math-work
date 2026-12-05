"""Build the bounded near-cubic refutation with recoverable proof rows."""
import argparse
import datetime
import gzip
import json
from pathlib import Path
import signal
import sys

from audit_rows import audit
from compact_rows import Compiler
from render_blocks import render


class Deadline(Exception):
    pass


class Journal(list):
    def __init__(self, writer):
        super().__init__()
        self.writer = writer

    def append(self, row):
        super().append(row)
        self.writer.write(json.dumps(row,separators=(',',':'))+'\n')
        if len(self) % 256 == 0:
            self.writer.flush()
            stamp = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
            print(f'{stamp} completed search rows recorded: {len(self)}', flush=True)


def build(args):
    args.out.mkdir(parents=True, exist_ok=True)
    journal = args.out/'rows.ndjson'
    engine = Compiler(args.bound, embeddings=True)
    if args.resume:
        if journal.exists():
            raise ValueError('the destination journal must be new when resuming')
        with gzip.open(args.resume,'rt') as inp, journal.open('w') as dest:
            for line in inp:
                dest.write(line)
    saved = []
    if journal.exists():
        with journal.open() as inp:
            for line in inp:
                saved.append(json.loads(line))
    def stop_at_deadline(signum, frame):
        raise Deadline()
    signal.signal(signal.SIGALRM, stop_at_deadline)
    signal.alarm(args.minutes*60)
    finished = None
    with journal.open('a') as writer:
        engine.rows = Journal(writer)
        for record in saved:
            list.append(engine.rows,record)
            n, edges = record[:2]
            fixed = frozenset(map(tuple,edges))
            engine.needed.append(fixed)
            idx = len(engine.rows)-1
            engine.lib.register_row(n,idx,engine.array(n,fixed))
        print('Starting with',len(saved),'completed rows',flush=True)
        try:
            root = engine.visit((0,0))
            finished = engine.reachable(root)
        except Deadline:
            print('Time slice exhausted; the journal preserves completed rows.',flush=True)
        finally:
            signal.alarm(0)
    with journal.open('rb') as src, gzip.open(args.out/'rows.ndjson.gz','wb',compresslevel=5) as dest:
        for line in src:
            dest.write(line)
    status = {'bound':args.bound,'generated_rows':len(engine.rows),'complete':finished is not None}
    if finished is not None:
        status.update(audit(json.loads(json.dumps(finished)),args.bound))
        (args.out/'certificate.json').write_text(json.dumps(finished,separators=(',',':'))+'\n')
        src = render(args.bound,json.loads(json.dumps(finished)))
        (args.out/'BoundTwentyOne.lean').write_text(src)
    (args.out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    print(json.dumps(status),flush=True)
    return 0 if finished is not None else 2


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound',type=int,default=21)
    parser.add_argument('--minutes',type=int,default=300)
    parser.add_argument('--resume',type=Path)
    parser.add_argument('--out',type=Path,required=True)
    sys.exit(build(parser.parse_args()))
