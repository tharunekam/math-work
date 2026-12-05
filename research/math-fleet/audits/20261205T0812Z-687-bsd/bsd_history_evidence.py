"""Reconstruct the historical object coverage and reconcile per-object evidence."""
import argparse
import base64
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sqlite3
import tempfile
from zipfile import ZipFile

PINS={
    'baseline.zip':'247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91',
    'partial.zip':'dcaf385da1b29bd2c0d1ac304e4e6c874325e79d7a538139670008e915b4bce8'
}
NAMES=['wp-birch-and-swinnerton-dyer-conjecture','WeierstrassCurve.Affine.NumberField.strongBSD','Erdos687.erdos_687.parts.i']


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def dumps(x):
    return json.dumps(x,separators=(',',':'),ensure_ascii=False)


def manifest(archives,root_supplement,out):
    with tempfile.TemporaryDirectory() as tmp:
        db={}
        for name,digest in PINS.items():
            raw=(archives/name).read_bytes()
            if sha(raw)!=digest:raise ValueError(name+' digest mismatch')
            file=Path(tmp)/(name+'.sqlite')
            with ZipFile(archives/name) as z:file.write_bytes(z.read('cache.sqlite'))
            db[name]=sqlite3.connect(file)
        allroots=dict(db['baseline.zip'].execute('SELECT oid,proofs FROM roots'))
        roots={oid:json.loads(s) for oid,s in db['partial.zip'].execute("SELECT oid,data FROM trees WHERE kind='root'")}
        supplement=json.loads(root_supplement.read_text())
        extra=supplement['root_to_directory']
        if set(extra)!=set(allroots)-roots.keys():raise ValueError('Incomplete root supplement')
        for oid,fields in extra.items():
            d={k:v for k,(mode,v) in fields.items() if int(mode,8)==0o40000}
            if d.get('proofs')!=allroots[oid]:raise ValueError('Disagreement in historical proof tree identities')
            roots[oid]=d
        proof={oid for oid in allroots.values() if oid}
        reduct={d['reductions'] for d in roots.values() if d.get('reductions')}
        if (len(allroots),len(proof),len(reduct))!=(60866,47119,11807):raise ValueError('Wrong tree counts')
        if proof & reduct:raise ValueError('Shared proof/reduction tree needs a two-entry index')
        inventory={'proofs':sorted(proof),'reductions':sorted(reduct)}
        out.write_text(dumps(inventory))
        return inventory


def reconcile(work,output):
    roster=json.loads((work/'bsd-trees.json').read_text())
    kinds={oid:k for k,ids in roster.items()for oid in ids}
    evidence={}
    sources={}
    folder=work/'alias-tree-evidence'
    for f in sorted(folder.glob('*.jsonl')):
        for line in f.read_bytes().splitlines():
            oid,rows=json.loads(line)
            if oid not in kinds:raise ValueError('Unknown object '+oid)
            if oid in evidence and rows!=evidence[oid]:raise ValueError('Conflicting receipts for '+oid)
            evidence[oid]=rows
            sources[oid]='local' if f.name.startswith('local-') else 'fetched'
    missing=set(kinds)-evidence.keys()
    hits={oid:rows for oid,rows in evidence.items() if rows}
    counts={k:{'expected':len(ids),'checked':sum(v in evidence for v in ids),'missing':sum(v in missing for v in ids)} for k,ids in roster.items()}
    slices={}
    output.mkdir(exist_ok=True,parents=True)
    parts=output/'slices';parts.mkdir(exist_ok=True)
    for nibble in '0123456789abcdef':
        subset=sorted(oid for oid in evidence if oid[0]==nibble)
        total=sum(oid[0]==nibble for oid in kinds)
        payload=''.join(dumps([oid,evidence[oid]])+'\n' for oid in subset).encode()
        packed=gzip.compress(payload,compresslevel=9,mtime=0)
        slices[nibble]={'expected':total,'checked':len(subset),'complete':len(subset)==total,
                        'uncompressed_sha256':sha(payload),'gzip_sha256':sha(packed),
                        'uncompressed_bytes':len(payload)}
        (parts/('nibble-'+nibble+'.ndjson.gz.b64')).write_text(base64.b64encode(packed).decode()+'\n')
    result={'snapshot_roots':60866,'targets':NAMES,'source_artifacts':PINS,
            'root_supplement_commit':'2da057fdda1e4b40e09cac3f3663114644c53351','object_roster_sha256':sha((work/'bsd-trees.json').read_bytes()),
            'directories':counts,'total':len(kinds),'checked':len(evidence),'unread':len(missing),'source':dict(Counter(sources.values())),
            'exact_hits':{oid:{'kind':kinds[oid],'paths':paths} for oid,paths in hits.items()},'slices':slices}
    (output/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
    print(dumps({k:result[k] for k in ('directories','total','checked','unread','source','exact_hits')}),flush=True)
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    cmds=p.add_subparsers(dest='operation',required=True)
    m=cmds.add_parser('manifest');m.add_argument('--archives',type=Path,required=True);m.add_argument('--root-supplement',type=Path,required=True);m.add_argument('--out',type=Path,required=True)
    a=cmds.add_parser('reconcile');a.add_argument('--work',type=Path,required=True);a.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    if args.operation=='manifest':manifest(args.archives,args.root_supplement,args.out)
    else:reconcile(args.work,args.output)
