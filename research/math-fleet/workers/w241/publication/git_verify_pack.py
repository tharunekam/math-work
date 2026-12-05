"""Verify a thin W241 packet with stock Git and four base objects, using a RAM-backed pack."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import zlib


def add_object(kind, data):
    number = {"commit": 1, "tree": 2}[kind]
    size = len(data)
    header = bytearray()
    byte = (number << 4) | (size & 15)
    size >>= 4
    while size:
        header.append(byte | 128)
        byte = size & 127
        size >>= 7
    header.append(byte)
    return bytes(header) + zlib.compress(data)


def verify(upstream, release):
    meta = json.loads((release/"clean.json").read_bytes())
    original = (release/"submission.pack").read_bytes()
    if len(original) != meta["pack_bytes"] or sha256(original).hexdigest() != meta["pack_sha256"]:
        raise ValueError("not the registered thin submission pack")
    if original[:8] != b"PACK\0\0\0\2" or sha1(original[:-20]).digest() != original[-20:]:
        raise ValueError("bad pack header or checksum")
    def git(repo, *args, handles=()):
        return subprocess.check_output(["git","--no-lazy-fetch","-C",repo,*args],pass_fds=handles)
    additional = []
    base_objects = []
    for kind, rev in [("commit",meta["base"]),("tree",meta["base"]+"^{tree}"),
                      ("tree",meta["base"]+":proofs"),("tree",meta["base"]+":reductions")]:
        oid = git(upstream,"rev-parse",rev).decode().strip()
        data = git(upstream,"cat-file",kind,oid)
        if sha1(kind.encode()+b" "+str(len(data)).encode()+b"\0"+data).hexdigest() != oid:
            raise ValueError("incorrect canonical base object")
        additional.append(add_object(kind,data))
        base_objects.append(oid)
    old_count = int.from_bytes(original[8:12], "big")
    completed = original[:8]+(old_count+4).to_bytes(4,"big")+original[12:-20]+b"".join(additional)
    completed += sha1(completed).digest()
    fd = os.memfd_create("w241-self-contained-pack",0)
    try:
        written = os.write(fd, completed)
        if written != len(completed):
            raise OSError("incomplete memfd write")
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp).resolve()
            bare = dest/"bare"
            subprocess.check_call(["git","init","--bare","-q",bare])
            # Four base Git objects stored without deltas were appended to the original
            # stream. Every compressed source and delta in the thin pack is intact.
            path = bare/"objects/pack"/("pack-"+sha1(completed[:-20]).hexdigest()+".pack")
            path.symlink_to("/proc/self/fd/"+str(fd))
            index = path.with_suffix(".idx")
            git(bare,"index-pack","--no-rev-index","-o",str(index),str(path),handles=(fd,))
            output = git(bare,"verify-pack","-v",str(index),handles=(fd,)).decode().splitlines()
            if not output or not output[-1].endswith(": ok"):
                raise ValueError("Git did not verify the recovered pack")
            head = meta["head"]
            if git(bare,"cat-file","commit",head,handles=(fd,)) != (release/"commit.raw").read_bytes():
                raise ValueError("recovered commit is not the declared raw commit")
            if git(bare,"rev-parse",head+"^{tree}",handles=(fd,)).decode().strip()!=meta["tree"]:
                raise ValueError("wrong recovered tree")
            changes=git(bare,"diff","--no-renames","--name-status",meta["base"],head,handles=(fd,)).decode().splitlines()
            if changes != ["A\t"+p for p in sorted(meta["files"])]:
                raise ValueError("unexpected clean diff")
            for name, row in meta["files"].items():
                raw = git(bare,"show",head+":"+name,handles=(fd,))
                if len(raw)!=row["bytes"] or sha256(raw).hexdigest()!=row["sha256"]:
                    raise ValueError("wrong source bytes: "+name)
    finally:
        os.close(fd)
    return {"verified_by_git":True,"git_version":subprocess.check_output(["git","--version"]).decode().strip(),
            "base":meta["base"],"head":head,"tree":meta["tree"],"base_objects":base_objects,
            "original_objects":old_count,"files":len(changes),"thin_sha256":meta["pack_sha256"],
            "self_contained_pack_sha1":sha1(completed[:-20]).hexdigest()}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream",type=Path)
    parser.add_argument("release", type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(args.upstream,args.release), indent=2))
