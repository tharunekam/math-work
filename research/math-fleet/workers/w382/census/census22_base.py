"""Prepare or restore the pinned proof dependencies for the full population-22 census."""
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import sys
import tarfile

from accepted_capacities import restore_capacities
from forward_tables import render_tables
from native_project import configure

HERE = Path(__file__).resolve().parent
OPTIONS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 65536"]


def write_source(build, name, lines):
    (build / (name + ".lean")).write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def pack(destination, paths):
    destination.parent.mkdir(exist_ok=True, parents=True)
    with destination.open("wb") as raw, gzip.GzipFile(
            fileobj=raw, mode="wb", mtime=0, filename="", compresslevel=3) as zipper:
        with tarfile.open(fileobj=zipper, mode="w") as archive:
            for path in sorted(paths):
                entry = archive.gettarinfo(str(path), arcname=path.name)
                assert path.is_file() and entry.isfile()
                entry.uid = entry.gid = entry.mtime = 0
                entry.uname = entry.gname = ""
                entry.pax_headers.clear()
                with path.open("rb") as source:
                    archive.addfile(entry, source)
    checksum = hashlib.sha256(destination.read_bytes()).hexdigest()
    destination.with_suffix(".sha256").write_text(checksum + "\n", encoding="ascii")
    return checksum


def unpack(path, build):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == path.with_suffix(".sha256").read_text().strip()
    build.mkdir(exist_ok=True, parents=True)
    seen = set()
    with tarfile.open(path, "r:gz") as archive:
        for member in archive:
            assert member.isfile() and PurePosixPath(member.name).name == member.name
            assert member.name not in seen
            seen.add(member.name)
            dst = build / member.name
            data = archive.extractfile(member).read()
            if dst.exists():
                assert dst.read_bytes() == data, member.name
            else:
                dst.write_bytes(data)


def prepare(build, prior, executable, output):
    stock, version, _ = configure(build, prior, executable)
    accepted = restore_capacities(build, version)
    reference = json.loads((HERE / "maxima-through-45.json").read_bytes())["caps"]
    assert accepted["capacities"] == reference
    # Extrema and WindowBound90 are not required by the interval upper-bound proof.
    # Reuse each existing original module, and compile the missing original imports.
    def restore(name):
        if name == "Std" or (build / (name + ".olean")).is_file():
            return
        if name in stock.BASE:
            relative, expected = stock.BASE[name]
            data = (prior / relative).read_bytes()
            assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == expected
        else:
            path = HERE / (name + ".lean")
            if not path.is_file():
                path = HERE.parent / "lean" / (name + ".lean")
            data = path.read_bytes()
        source = build / (name + ".lean")
        source.write_bytes(data)
        for dependency in stock.imports(source):
            restore(dependency)
        stock.kernel(build, name)

    restore("Population22Partition")
    exports = stock.audit(build, "AuditPopulation22Partition",
        [("Population22Partition", "FourTermInterval.Population22Partition." + name)
         for name in ("goodWord_sound", "singleton", "obstructed", "combine", "Slice.append", "complete")]
        + [("PrefixCatalogue", "FourTermInterval.PrefixCatalogue.covers")])
    name = "Population22Data"
    lines = ["import Population22Partition", "import ForwardCap44", "",
             "namespace FourTermInterval.Capped.Full22Data", *OPTIONS, ""]
    lines += render_tables(45, reference)
    lines += ["end FourTermInterval.Capped.Full22Data"]
    write_source(build, name, lines)
    stock.kernel(build, name)
    record = {"worker": os.environ["GITHUB_SHA"], "compiler": version, "ordinary_upper_run": 47599167474,
              "generic_axioms": exports, "exit_status": 0}
    (build / "population22-base.json").write_text(json.dumps(record, indent=2) + "\n")
    wanted = [p for p in build.iterdir() if p.suffix in (".lean", ".olean")] + [build / "population22-base.json"]
    record["archive_sha256"] = pack(output / "census22-base.tar.gz", wanted)
    print(json.dumps(record), flush=True)

if __name__ == "__main__":
    prepare(*(Path(arg).resolve() for arg in sys.argv[1:]))
