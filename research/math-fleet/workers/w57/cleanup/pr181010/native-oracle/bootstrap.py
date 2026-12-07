"""Run pinned Lean with only its Linux frontend and Init.Prelude. Requires curl and Linux memfd_create."""
from argparse import ArgumentParser
import binascii
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import zlib

URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.zip"
VERSION_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FRONTEND = {
    "bin/lean": (9024, "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"),
    "lib/lean/libInit_shared.so": (6232, "2f96493ac9046f64ec7bcb78102a4c1e7cd9a7042487f246af45eda8a96667f5"),
    "lib/lean/libleanshared_1.so": (6232, "2f96493ac9046f64ec7bcb78102a4c1e7cd9a7042487f246af45eda8a96667f5"),
    "lib/lean/libleanshared_2.so": (6232, "2f96493ac9046f64ec7bcb78102a4c1e7cd9a7042487f246af45eda8a96667f5"),
    "lib/lean/libleanshared.so": (230925168, "23d636cac1cadcba37beac30eff9b9b20d66cee726cf5defb4ae39f1284a3e5a"),
}
PRELUDE = ["lib/lean/Init/Prelude" + ending for ending in
           (".olean", ".olean.server", ".olean.private", ".ir")]
OPTIONS = ["-j1", "-M512", "-DmaxHeartbeats=8000000", "-DmaxRecDepth=25000"]

def byte_range(start, end):
    return subprocess.check_output(["curl", "-fsSL", "--retry", "2", "--max-time", "75",
                                    "--max-filesize", str(end - start + 1), "--range", f"{start}-{end}", URL])

def directory():
    data = byte_range(893903495, 896280622)
    items = {}
    offset = 0
    while offset < len(data):
        fields = struct.unpack_from("<4s6H3I5H2I", data, offset)
        assert fields[0] == b"PK\x01\x02"
        name_len, extra_len, comment_len = fields[10:13]
        name = data[offset + 46:offset + 46 + name_len].decode().removeprefix("lean-4.33.1-linux/")
        offset += 46 + name_len + extra_len + comment_len
        if name in FRONTEND or name in PRELUDE:
            items[name] = (fields[16], fields[4], fields[7], fields[8], fields[9])
    assert set(items) == set(FRONTEND) | set(PRELUDE)
    return items

def member(info, destination):
    offset, method, crc, compressed, size = info
    hdr = struct.unpack("<4s5H3I2H", byte_range(offset, offset + 29))
    assert hdr[0] == b"PK\x03\x04" and hdr[3] == method and method in (0, 8)
    start = offset + 30 + hdr[-1] + hdr[-2]
    data = byte_range(start, start + compressed - 1)
    decomp = zlib.decompressobj(-15) if method == 8 else None
    hash_value, checksum, written = sha256(), 0, 0
    def write(chunk):
        nonlocal checksum, written
        destination.write(chunk)
        hash_value.update(chunk)
        checksum = binascii.crc32(chunk, checksum)
        written += len(chunk)
    for pos in range(0, len(data), 32768):
        chunk = data[pos:pos + 32768]
        write(decomp.decompress(chunk) if decomp else chunk)
    if decomp:
        write(decomp.flush())
    assert written == size and checksum == crc
    destination.flush()
    return written, hash_value.hexdigest()

def run(files, receipts, temp_parent):
    idx = directory()
    receipts.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=temp_parent) as tmp:
        root = Path(tmp)
        available = int(next(line for line in Path("/proc/meminfo").read_text().splitlines()
                             if line.startswith("MemAvailable:")).split()[1]) * 1024
        if available < 950_000_000:
            raise RuntimeError("Insufficient memory to stage the pinned frontend with a bounded reserve")
        fds = []
        members = {}
        try:
            for name, info in idx.items():
                target = root / name
                target.parent.mkdir(parents=True, exist_ok=True)
                if name.endswith(".so"):
                    fd = os.memfd_create(target.name, flags=0)
                    fds.append(fd)
                    target.symlink_to(f"/proc/self/fd/{fd}")
                    handle = os.fdopen(fd, "wb", closefd=False)
                else:
                    handle = target.open("wb")
                with handle:
                    result = member(info, handle)
                if name in FRONTEND:
                    assert result == FRONTEND[name]
                members[name] = {"size": result[0], "sha256": result[1]}
            binary = root / "bin" / "lean"
            binary.chmod(0o755)
            env = dict(os.environ, LEAN_SYSROOT=str(root), LD_LIBRARY_PATH=str(root / "lib/lean"))
            kwargs = dict(pass_fds=tuple(fds), env=env, capture_output=True, text=True)
            version = subprocess.run([str(binary), "--version"], check=True, timeout=30, **kwargs)
            assert not version.stderr and VERSION_COMMIT in version.stdout
            (receipts / "toolchain.json").write_text(json.dumps(
                {"url": URL, "version": version.stdout.strip(), "members": members}, indent=2) + "\n")
            for path in files:
                source_digest = sha256(path.read_bytes()).hexdigest()
                result = subprocess.run([str(binary), *OPTIONS, str(path)], timeout=300, **kwargs)
                assert sha256(path.read_bytes()).hexdigest() == source_digest
                record = {"file": str(path), "sha256": source_digest, "version": version.stdout.strip(),
                          "command": ["lean", *OPTIONS, str(path)], "exit_code": result.returncode,
                          "stdout": result.stdout, "stderr": result.stderr}
                (receipts / (path.stem + ".receipt.json")).write_text(json.dumps(record, indent=2) + "\n")
                expected = 1 if path.stem == "deliberate_false_assertion" else 0
                if result.returncode != expected:
                    raise RuntimeError(f"{path}: expected exit {expected}, received {result.returncode}")
                print(path.name, "exit", result.returncode, flush=True)
        finally:
            for fd in fds:
                os.close(fd)

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--receipts", required=True, type=Path)
    parser.add_argument("--temp-parent", required=True, type=Path)
    parser.add_argument("files", nargs="+", type=Path)
    options = parser.parse_args()
    run(options.files, options.receipts, options.temp_parent)
