"""Extract exact remaining graph theorems from the reproduced seven-file candidate."""
import hashlib
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from paired_packet import build


def prefix(source, distance):
    marker = "namespace Erdos64BoundedCycles.LocalDistance" + str(distance) + "\n"
    result = source[:source.index(marker)]
    return re.sub(r"^import OMAReductions\.\S+\n", "", result, count=1,
                  flags=re.M).rstrip() + "\n"


def prepare(worker, target, distance):
    expected = json.loads((worker / "checker/paired-packet.json").read_bytes())
    native = json.loads((worker / "checker/paired-remaining.json").read_bytes())
    matches = [entry for entry in native["cases"] if entry["distance"] == distance]
    if len(matches) != 1:
        raise ValueError("unexpected native case")
    record = matches[0]
    with TemporaryDirectory() as temporary:
        packet = Path(temporary)
        computed = build(worker, packet)
        files = {entry["role"]: (packet / entry["path"]).read_bytes().decode("utf-8")
                 for entry in expected["files"]}
    common = prefix(files["distance 2"], 2)
    source = files["distance " + str(distance)] if distance <= 5 else files["distance six or greater"]
    core = prefix(source, distance) if distance <= 5 else common
    namespace = "Erdos64BoundedCycles.LocalDistance" + str(distance)
    start = source.index("namespace " + namespace + "\n")
    marker = "end " + namespace + "\n"
    stop = source.index(marker, start) + len(marker)
    section = source[start:stop].strip()
    header = "import " + record["core_module"] + "\n\n"
    whole = header + section + "\n\n#print axioms " + namespace + ".complete\n"
    first = section.index(
        "\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem page0")
    sample = (header + section[:first] +
              "\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n" +
              "theorem firstBlock : Segment 0 16 := by decide +kernel\n\n" +
              "#print axioms firstBlock\n\nend " + namespace + "\n")
    target.mkdir(parents=True, exist_ok=True)
    sources = (
        (record["core_module"], core, record["core_sha256"]),
        (record["module"], whole, record["source_sha256"]),
        (record["sample_module"], sample, record["sample_sha256"]),
    )
    for name, source, digest in sources:
        raw = source.encode("utf-8")
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError("changed exact native source " + name)
        (target / (name + ".lean")).write_bytes(raw)
    return record, computed
