#!/usr/bin/env python3
"""Rebuild each finite prime-covering state tree and bind it to its arithmetic observations."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip
import json
from replay_row import make_tree

def main():
    cli=ArgumentParser(description=__doc__);cli.add_argument('archive',type=Path);cli.add_argument('receipt',type=Path)
    args=cli.parse_args();rows=[]
    with gzip.open(args.archive,'rt') as stream:
        for line in stream:
            row=json.loads(line);tree=make_tree(row)
            rows.append({'w':row['w'],'states':len(tree),'edges':sum(len(x[2]) for x in tree),
                         'counts':row['counts'],'tree_sha256':sha256(json.dumps(tree,separators=(',',':')).encode()).hexdigest()})
            if len(rows)%100==0:print(len(rows),sum(r['states'] for r in rows),flush=True)
    total={'method':'Python reconstruction of every state and edge by complete (raw slab, numerator, denominator, tags) key against the source arithmetic archive. The separate native row table and separately kernel-checked prime-cover rows have their own receipts.',
           'row_archive_sha256':sha256(args.archive.read_bytes()).hexdigest(),'row_count':len(rows),
           'states':sum(r['states'] for r in rows),'edges':sum(r['edges'] for r in rows),'rows':rows}
    if total['edges']!=total['states']-total['row_count']:raise ValueError('Wrong edge count')
    args.receipt.write_text(json.dumps(total,indent=2)+'\n')
    print(total['row_count'],total['states'],total['edges'],flush=True)
if __name__=='__main__':main()
