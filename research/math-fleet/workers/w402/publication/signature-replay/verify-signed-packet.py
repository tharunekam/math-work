"""Verify an archived LeftToSolve packet against a separately pinned OpenSSH key.

Usage: python3 verify-signed-packet.py packet.raw.json EXPECTED_PUBLIC_KEY_SHA256
The output records the HTTP receipt sequences alongside the signed file identities.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def verify(path, expected_key_sha256):
    raw = path.read_bytes()
    packet = json.loads(raw)
    handle = packet["handle"]
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}", handle):
        raise ValueError("invalid GitHub handle")
    manifest = packet["manifest"].encode("utf-8")
    armor = packet["signature"].encode("ascii")
    lines = armor.splitlines()
    if len(lines) < 3 or lines[0] != b"-----BEGIN SSH SIGNATURE-----" or lines[-1] != b"-----END SSH SIGNATURE-----":
        raise ValueError("invalid armored signature")
    wire = base64.b64decode(b"".join(lines[1:-1]), validate=True)
    if wire[:10] != b"SSHSIG"+struct.pack(">I", 1):
        raise ValueError("unexpected OpenSSH signature version")
    def field(blob, offset):
        if offset < 0 or offset+4 > len(blob):
            raise ValueError("short length")
        size = struct.unpack_from(">I", blob, offset)[0]
        start = offset+4
        if start+size > len(blob):
            raise ValueError("short string")
        return blob[start:start+size],start+size
    key, offset = field(wire, 10)
    namespace, offset = field(wire, offset)
    reserved, offset = field(wire, offset)
    hash_alg, offset = field(wire, offset)
    sig, offset = field(wire, offset)
    if offset!=len(wire) or namespace!=b"lefttosolve-submit" or reserved or hash_alg not in (b"sha256",b"sha512"):
        raise ValueError("unexpected signing domain")
    key_alg,_ = field(key,0)
    signature_alg,sig_pos = field(sig,0)
    _,sig_stop = field(sig,sig_pos)
    if sig_stop!=len(sig) or key_alg.decode("ascii")!=packet["key_type"]:
        raise ValueError("invalid embedded key metadata")
    sha = lambda b: hashlib.sha256(b).hexdigest()
    if len(expected_key_sha256)!=64 or sha(key)!=expected_key_sha256.lower():
        raise ValueError("unexpected public key")
    lines = manifest.decode("utf-8").splitlines()
    if not lines or lines[0]!="lefttosolve submission v1" or [x for x in lines if x.startswith("handle ")]!=["handle "+handle]:
        raise ValueError("manifest identity")
    files = {}
    for line in lines:
        if not line.startswith("file "):
            continue
        marker, entry, blob, digest = line.split(" ")
        if entry in files or not re.fullmatch(r"[0-9a-f]{40}",blob) or not re.fullmatch(r"[0-9a-f]{64}",digest):
            raise ValueError("invalid or repeated manifest row")
        files[entry] = (blob,digest)
    rows = packet["receipts"]
    if not files or len(files)!=packet["files"] or len(files)!=packet["accepted"] or packet["rejected"] or len(rows)!=len(files):
        raise ValueError("incomplete accepted-manifest coverage")
    if {r["path"] for r in rows}!=set(files) or len({r["seq"] for r in rows})!=len(rows):
        raise ValueError("receipt coverage")
    for row in rows:
        if (row["gitBlob"],row["sha256"])!=files[row["path"]] or row["sigDigest"]!=sha(wire):
            raise ValueError("signed object mismatch")
        if row["handle"]!=handle or row["submission"]!=packet["id"]:
            raise ValueError("receipt provenance")
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        signature=root/"packet.sig"
        signers=root/"allowed_signers"
        signature.write_bytes(armor)
        signers.write_bytes(handle.encode()+b" "+key_alg+b" "+base64.b64encode(key)+b"\n")
        command=["ssh-keygen","-Y","verify","-f",str(signers),"-I",handle,"-n","lefttosolve-submit","-s",str(signature)]
        good=subprocess.run(command,input=manifest,capture_output=True,timeout=15)
        bad=subprocess.run(command,input=manifest+b"\n",capture_output=True,timeout=15)
        if good.returncode!=0 or bad.returncode==0:
            raise ValueError("OpenSSH positive or altered-message control failed")
    return {
        "id":packet["id"], "handle":handle, "packet_sha256":sha(raw), "manifest_sha256":sha(manifest),
        "public_key_sha256":sha(key),"key_type":key_alg.decode(),"hash":hash_alg.decode(),
        "signature_scheme":signature_alg.decode(),"signature_blob_sha256":sha(wire),
        "signature_verify_exit":good.returncode, "altered_manifest_exit":bad.returncode,
        "verifier_stdout":good.stdout.decode().strip(),"verifier_stderr":good.stderr.decode().strip(),
        "files":len(files), "receipts":[{"seq":r["seq"],"path":r["path"],"state":r["state"]} for r in rows],
    }


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    parser.add_argument("public_key_sha256",help="trusted SHA-256 of the binary RFC 4253 public key")
    args=parser.parse_args()
    print(json.dumps(verify(args.packet,args.public_key_sha256),indent=2))
