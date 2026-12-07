"""Rebuild canonical square and dissection inventories from their original Git objects."""
import base64
import hashlib
import io
import json
import subprocess
import zipfile
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(["git", "-C", str(HERE), "rev-parse", "--show-toplevel"],text=True).strip())
CFG = json.loads((HERE / "sources.json").read_text())

def blob(sha):
    raw = subprocess.check_output(["git", "-C", str(ROOT), "cat-file", "blob", sha])
    actual = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if actual != sha:
        raise ValueError(f"wrong Git object for {sha}")
    return raw

def git_file(rev, path):
    sha = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", rev+":"+path],
                                  text=True).strip()
    return blob(sha)

def decode_varints(raw):
    value = shift = 0
    for a in raw:
        value |= (a & 127) << shift
        if a & 128:
            shift += 7
        else:
            yield value
            value = shift = 0
    if shift:
        raise ValueError("truncated varint")

def load_rules():
    seen = set()
    index = json.loads(git_file(CFG["oldCommit"], CFG["old"]+"/index.json"))
    for part in index["parts"]:
        data = git_file(CFG["oldCommit"], CFG["old"]+"/"+part["name"])
        values = iter(decode_varints(base64.b64decode(data)))
        parent = mask = count = 0
        for advance in values:
            if advance:
                parent += advance
                mask = 0
            mask += next(values)
            seen.add((parent, mask))
            count += 1
            if count == 1:
                assert [parent, format(mask,"x")] == part["first"]
        assert count == part["count"] and [parent, format(mask,"x")] == part["last"]
    assert len(seen) == 130935
    newer = set()
    index = json.loads(git_file(CFG["newCommit"], CFG["new"]+"/index.json"))
    for part in index["files"]:
        data = json.loads(git_file(CFG["newCommit"], CFG["new"]+"/"+part["name"]))
        assert len(data["rows"]) == part["count"]
        for parent, hexmask, *_ in data["rows"]:
            newer.add((parent,int(hexmask,16)))
    assert len(newer) == 59680 and not (newer & seen)
    return seen | newer, newer

def read_square_masks():
    with zipfile.ZipFile(io.BytesIO(blob(CFG["sourceArchiveBlob"]))) as ar:
        src = ar.read("load_corpus.py").decode()
        manifest = json.loads(ar.read("full-mask-manifest.json"))
        reported = json.loads(ar.read("n100-all-pair-anchors.json"))
    # Reuse the original census decoder pinned by the outer archive's Git hash.
    mod = {"__name__": "w101_original_census"}
    exec(compile(src,"load_corpus.py","exec"), mod)
    masks = set()
    for entry in manifest["files"]:
        count = 0
        before = len(masks)
        for m in mod["inventories"](entry, blob(entry["blob"])):
            masks.add(m)
            count += 1
        assert (count,len(masks)-before) == (entry["rows"],entry["new_masks"])
    encoded = mod["encode"](masks)
    assert len(masks)==1445768 and hashlib.sha256(encoded).hexdigest()==manifest["encoded_sha256"]
    for h in reported["extension_source_blobs"]:
        for row in json.loads(blob(h))["squares"]:
            width,height,hexmask=row[0].split("/")
            assert width == height
            masks.add(int(hexmask,16))
    assert len(masks)==1452589
    return masks,reported["sides"]

def grouped_inputs(outdir):
    from math import isqrt
    dimensions = json.loads((outdir/"dimensions.json").read_text())
    sources = json.loads((outdir/"signed-square-templates.json").read_text())
    limits = {}
    for n,a,b in dimensions:
        for s in (a,b):
            limits[s]=max(n,limits.get(s,0))
    masks, reference = read_square_masks()
    possible = defaultdict(set)
    tabs = [[sum((8*j+i+1)*(8*j+i+2) for i in range(8) if byte>>i&1)
             for byte in range(256)] for j in range(20)]
    for m in masks:
        if m.bit_length()>160:
            continue
        area=sum(tabs[j][a] for j,a in enumerate(m.to_bytes(20,"little")))
        s=isqrt(area)
        if area != s*s:
            raise ValueError("invalid square inventory")
        if s in limits and m.bit_length()<=limits[s]:
            possible[s].add(m)
    for h,s,*_ in sources:
        m=int(h,16)
        if m.bit_length()<=limits[s]:
            possible[s].add(m)
    assert sum(map(len,possible.values())) == 125468
    assert all(int(x,16) in possible[int(s)] for s,ms in reference.items() for x in ms)
    return dimensions,sources,possible
