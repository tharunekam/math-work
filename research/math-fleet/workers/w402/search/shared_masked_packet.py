"""Use the shared reversed path search in the exact seven edge-mask candidates."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from masked_packet import build as build_masked
from natural_seven import module_body


def replace_actions(source, distances, shared):
    anchor = "private theorem sameBool"
    if source.count(anchor) != 1:
        raise ValueError("missing unique common helper anchor")
    source = source.replace(anchor, shared + "\n\n" + anchor)
    for distance in distances:
        namespace = "Erdos64BoundedCycles.LocalDistance" + str(distance)
        start = source.index("namespace " + namespace + "\n")
        stop = source.index("end " + namespace + "\n", start)
        section = source[start:stop]
        automatic = distance == 4
        old = ("automaticActions" if automatic else "ranklessActions") + (
            " i r.pivot r.neighborhoods r.seen "
            "(r.order+(if r.order < 21 then 1 else 0)) 0 r.residual")
        new = "sharedClosingActions " + ("true" if automatic else "false") + (
            " i r.pivot r.neighborhoods r.seen "
            "(r.order+(if r.order < 21 then 1 else 0)) r.residual")
        if section.count(old) != 1:
            raise ValueError("unexpected row action constructor")
        source = source[:start] + section.replace(old, new) + source[stop:]
    return source


def build(worker, output):
    baseline = json.loads((worker / "checker/masked-packet.json").read_bytes())
    expected = json.loads((worker / "checker/shared-masked-packet.json").read_bytes())
    shared = module_body(worker, "SharedClosingLayers")
    verified = {}
    with TemporaryDirectory() as temp:
        scratch = Path(temp)
        computed = build_masked(worker, scratch)
        for item in baseline["files"]:
            identity = {key:item[key] for key in ("bytes","sha256")}
            if computed[item["path"]] != identity:
                raise ValueError("changed edge-mask source: " + item["path"])
        for item in expected["files"]:
            raw = (scratch / item["path"]).read_bytes()
            role = item["role"]
            if role == "distance six or greater":
                raw = replace_actions(raw.decode("utf-8"),range(6,10),shared).encode("utf-8")
            elif role.startswith("distance ") and role[-1].isdigit():
                raw = replace_actions(raw.decode("utf-8"),[int(role[-1])],shared).encode("utf-8")
            digest = hashlib.sha256(raw).hexdigest()
            if len(raw) != item["bytes"] or digest != item["sha256"]:
                raise ValueError("changed shared-layer source: " + item["path"])
            if len(raw) > 512 * 1024 or b'"' in raw:
                raise ValueError("invalid upstream source format: " + item["path"])
            target = output / item["path"]
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(raw)
            verified[item["path"]] = {"bytes":len(raw),"sha256":digest}
    return verified


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.worker.resolve(),args.output.resolve()),indent=2,sort_keys=True))
