"""Recover and validate the W241 Git pack in memory, using four immutable base objects."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
import zlib


def object_id(kind, data):
    return sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def integer(data, index):
    value, bits = 0, 0
    while True:
        byte = data[index]
        index += 1
        value |= (byte & 127) << bits
        if byte < 128:
            return value, index
        bits += 7


def delta(base, program):
    old_size, index = integer(program, 0)
    new_size, index = integer(program, index)
    if old_size != len(base):
        raise ValueError("wrong delta base size")
    out = bytearray()
    while index < len(program):
        opcode = program[index]
        index += 1
        if opcode == 0:
            raise ValueError("reserved delta instruction")
        if opcode < 128:
            stop = index + opcode
            if stop > len(program):
                raise ValueError("truncated delta literal")
            out.extend(program[index:stop])
            index = stop
            continue
        offset, size = 0, 0
        for bit in range(7):
            if opcode & (1 << bit):
                byte = program[index]
                index += 1
                if bit < 4:
                    offset |= byte << (8 * bit)
                else:
                    size |= byte << (8 * (bit-4))
        size = size or 65536
        if offset+size > len(base):
            raise ValueError("delta copy exceeds its base")
        out.extend(base[offset:offset+size])
    if len(out) != new_size:
        raise ValueError("wrong reconstructed object size")
    return bytes(out)


def unpack(data, supplied):
    if data[:4] != b"PACK" or int.from_bytes(data[4:8], "big") not in (2,3):
        raise ValueError("invalid Git pack header")
    if sha1(data[:-20]).digest() != data[-20:]:
        raise ValueError("bad Git pack trailer")
    count = int.from_bytes(data[8:12], "big")
    at = 12
    entries = []
    kinds = {1:"commit", 2:"tree", 3:"blob", 4:"tag"}
    for _ in range(count):
        start = at
        char = data[at]
        at += 1
        kind, size, shift = (char >> 4) & 7, char & 15, 4
        while char & 128:
            char = data[at]
            at += 1
            size |= (char & 127) << shift
            shift += 7
        dependency = None
        if kind == 6:
            char = data[at]
            at += 1
            distance = char & 127
            while char & 128:
                char = data[at]
                at += 1
                distance = (distance+1)*128 + (char & 127)
            dependency = start - distance
        elif kind == 7:
            dependency = data[at:at+20].hex()
            at += 20
        elif kind not in kinds:
            raise ValueError("reserved Git object type")
        compressed = zlib.decompressobj()
        inflated = compressed.decompress(data[at:-20])
        if not compressed.eof or len(inflated) != size:
            raise ValueError("incomplete or malformed packed object")
        at = len(data)-20-len(compressed.unused_data)
        entries.append((start, kinds.get(kind), dependency, inflated))
    if at != len(data)-20:
        raise ValueError("unexpected bytes before pack trailer")
    objects, offsets, found = dict(supplied), {}, set()
    pending = entries
    while pending:
        next_pass = []
        for start, kind, dependency, body in pending:
            if dependency is not None:
                base = offsets.get(dependency) if isinstance(dependency,int) else objects.get(dependency)
                if base is None:
                    next_pass.append((start,kind,dependency,body))
                    continue
                kind, raw = base
                body = delta(raw,body)
            oid = object_id(kind,body)
            if oid in found:
                raise ValueError("a pack object appeared twice")
            objects[oid] = offsets[start] = (kind,body)
            found.add(oid)
        if len(next_pass) == len(pending):
            raise ValueError("missing a Git delta base")
        pending = next_pass
    return objects, found


def tree(body):
    result = {}
    at = 0
    while at < len(body):
        end = body.index(b"\0", at)
        mode, name = body[at:end].split(b" ", 1)
        oid = body[end+1:end+21]
        if name in result or len(oid) != 20:
            raise ValueError("malformed Git tree")
        result[name] = (mode, oid.hex())
        at = end+21
    return result


def verify(upstream, directory):
    meta = json.loads((directory/"clean.json").read_bytes())
    def git(*args):
        return subprocess.check_output(["git","--no-lazy-fetch","-C",upstream,*args])
    source = {}
    for kind, spec in [("commit",meta["base"]),("tree",meta["base"]+"^{tree}"),
                       ("tree",meta["base"]+":proofs"),("tree",meta["base"]+":reductions")]:
        oid = git("rev-parse",spec).decode().strip()
        body = git("cat-file",kind,oid)
        if object_id(kind,body) != oid:
            raise ValueError("wrong base object")
        source[oid] = kind,body
    data = (directory/"submission.pack").read_bytes()
    if sha256(data).hexdigest() != meta["pack_sha256"] or len(data) != meta["pack_bytes"]:
        raise ValueError("wrong packet SHA-256 or size")
    objects, new = unpack(data,source)
    commit = objects[meta["head"]]
    if commit != ("commit",(directory/"commit.raw").read_bytes()):
        raise ValueError("raw commit differs")
    headers = commit[1].split(b"\n\n",1)[0].decode().splitlines()
    if [s[7:] for s in headers if s.startswith("parent ")] != [meta["base"]]:
        raise ValueError("not parented directly on the immutable canonical base")
    if [s[5:] for s in headers if s.startswith("tree ")] != [meta["tree"]]:
        raise ValueError("wrong committed tree")
    root_id = git("rev-parse",meta["base"]+"^{tree}").decode().strip()
    original = tree(source[root_id][1])
    current = tree(objects[meta["tree"]][1])
    must_add = {meta["head"], meta["tree"]}
    if set(original) != set(current):
        raise ValueError("root path changed")
    for name,entry in original.items():
        if name not in (b"proofs",b"reductions"):
            if current[name] != entry:
                raise ValueError("unrelated top-level directory changed")
            continue
        m0,t0=entry; m1,t1=current[name]
        if m0 != m1 or m1 != b"40000":
            raise ValueError("directory mode changed")
        before = tree(source[t0][1])
        after = tree(objects[t1][1])
        must_add.add(t1)
        expected=dict(before)
        for path,spec in meta["files"].items():
            folder,filename=path.encode().split(b"/")
            if folder!=name:continue
            if filename in before:
                raise ValueError("source path already existed on canonical")
            oid=spec["blob"];must_add.add(oid)
            if objects[oid][0]!="blob":raise ValueError("expected a source blob")
            source_bytes=objects[oid][1]
            if len(source_bytes)!=spec["bytes"] or sha256(source_bytes).hexdigest()!=spec["sha256"]:
                raise ValueError("incorrect submitted source")
            expected[filename]=(b"100644",oid)
        if after!=expected:
            raise ValueError("the clean tree changed paths outside the five verified files")
    if new!=must_add or len(new)!=9:
        raise ValueError("unexpected Git objects in release packet")
    return {"base":meta["base"],"head":meta["head"],"tree":meta["tree"],"base_objects":list(source),
            "new_objects":len(new),"files":len(meta["files"]),"pack_sha256":meta["pack_sha256"],
            "pack_bytes":len(data),"roundtrip":True}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream",type=Path)
    parser.add_argument("release",type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(args.upstream,args.release),indent=2))
