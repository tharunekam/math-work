"""Invert immutable source-tree deltas into a portable PR-head bitmap for each path and Git blob."""
import argparse
import gzip
import hashlib
import json
import os
import re
import tempfile
import time
from pathlib import Path
from urllib.request import Request, urlopen
from zipfile import ZipFile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("manifest",type=Path)
parser.add_argument("output",type=Path)
parser.add_argument("shards",type=int,nargs="*")
parser.add_argument("--archive-dir", type=Path, help="Read original artifact ZIPs named <id>.zip from this directory.")
args=parser.parse_args()
args.output.mkdir(parents=True,exist_ok=True)
manifest=json.loads(args.manifest.read_text())
items=manifest["shards"] if isinstance(manifest,dict) else manifest
# The source writer emits ordinary Git paths in compact JSON. Reject unsupported names explicitly.
tree=re.compile(rb'"(proofs|reductions)/([a-f0-9]{40})":\{')
entry=re.compile(rb'"([^"\\]{1,900}\.lean)":\["([AMD])","([a-f0-9]{40})"')

def open_archive(artifact_id):
    if args.archive_dir is not None:
        return (args.archive_dir / f"{artifact_id}.zip").open("rb")
    url = f"https://nightly.link/tharunekam/math-work/actions/artifacts/{artifact_id}.zip"
    return urlopen(Request(url, headers={"User-Agent": "Immutable formal-math PR-head index"}), timeout=90)

def index_shard(item):
    output=args.output/(str(item['id'])+'.json.gz')
    if output.exists():
        with gzip.open(output) as f: prior=json.load(f)
        if prior["archive_sha256"]==item["sha256"] and len(prior["heads"])==item["confirmed"]:
            print("already verified",item["id"],flush=True)
            return
    start=time.monotonic()
    archive_digest=hashlib.sha256()
    with tempfile.TemporaryFile() as tmp, open_archive(item["id"]) as response:
        while data:=response.read(1<<20):
            tmp.write(data);archive_digest.update(data)
        assert archive_digest.hexdigest()==item['sha256'] and tmp.tell()==item['bytes']
        tmp.seek(0)
        with ZipFile(tmp) as archive, archive.open(archive.namelist()[0]) as src:
            first=src.read(250000)
            marker=b',"relative_trees":{'
            cut=first.index(marker)
            head=json.loads(first[:cut]+b'}')["confirmed"]
            heads=sorted(head,key=lambda n:int(n.split('@')[0]))
            assert len(heads)==item['confirmed']
            masks={}
            for bit,n in enumerate(heads):
                for directory,oid in head[n]["dirs"].items():
                    key=(directory.encode(),oid.encode())
                    masks[key]=masks.get(key,0) | (1<<bit)
            cursor=first[cut+len(marker):]
            carry=b''
            directory=None
            current=0
            hits={}
            count=0
            while True:
                buf=carry+cursor
                end=max(0,len(buf)-1100) if cursor else len(buf)
                # Directory markers and leaf entries have disjoint prefixes.
                # Keep their left-to-right ordering before applying the directory bit mask.
                trees=iter(tree.finditer(buf))
                following=next(trees,None)
                for m in entry.finditer(buf):
                    if m.start()>=end:break
                    while following is not None and following.start()<m.start():
                        directory=following[1];current=masks.get((directory,following[2]),0)
                        following=next(trees,None)
                    if m[2]!=b'D' and current:
                        pair=(directory+b'/'+m[1],m[3])
                        hits[pair]=hits.get(pair,0)|current
                        count+=1
                while following is not None and following.start()<end:
                    directory=following[1];current=masks.get((directory,following[2]),0)
                    following=next(trees,None)
                if not cursor:break
                carry=buf[end:];cursor=src.read(2<<20)
    # Every bit indexes a complete original immutable PR head. Repeated paths carry one bitset.
    rows=[[path.decode(),blob.decode(),format(bits,'x')] for (path,blob),bits in sorted(hits.items())]
    result={'archive_sha256':archive_digest.hexdigest(),'source_id':item['id'],
            'heads':[[n,head[n].get('head',head[n].get('sha')),head[n]['dirs']]for n in heads],
            'positive_tree_entries':count,'paths':rows}
    assert all(re.fullmatch(r"[0-9a-f]{40}", sha) for _,sha,_ in result["heads"])
    temp=output.with_suffix('.writing')
    with gzip.open(temp,'wt',encoding='utf-8',compresslevel=4) as f:
        json.dump(result,f,separators=(',',':'))
    os.replace(temp,output)
    print(item['id'],len(heads),'heads',count,'entries',len(rows),'distinct path/blob pairs',
          output.stat().st_size,'bytes',round(time.monotonic()-start,2),'seconds',flush=True)

for i in args.shards or range(len(items)):
    index_shard(items[i])
