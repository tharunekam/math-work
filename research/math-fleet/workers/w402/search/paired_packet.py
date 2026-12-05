"""Regenerate the seven complete graph candidates with one sequential pass per row."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from natural_seven import module_body
from shared_masked_packet import build as build_shared


def declaration(source, name):
    first = source.index("theorem " + name + " ")
    end = re.search(r"(?m)^(?:/--|(?:theorem|def|abbrev|structure|inductive|namespace|end)\b)",
                    source[first+1:])
    if end is None:
        raise ValueError("declaration boundary is missing")
    stop = first + 1 + end.start()
    return first, stop, source[first:stop].strip()


def render(source, distances, body, original_reduction):
    automatic = len(distances) == 1 and distances[0] == 4
    obsolete = source.index("def automaticResidual " if automatic else "def searchClosingCycle ")
    following = source.index("/-- Number of subsets", obsolete)
    source = source[:obsolete] + source[following:]
    unused = "sharedRanklessResidual" if automatic else "sharedAutomaticResidual"
    first = source.index("def " + unused + " ")
    following = source.index("def sharedAutomaticResidual " if automatic else "def actionsWithResidual ", first)
    source = source[:first] + source[following:]
    first = source.index("def sharedClosingActions ")
    following = source.index("\n\nprivate theorem sameBool", first)
    action_name = "sharedAutomaticActions" if automatic else "sharedRanklessActions"
    residual_name = "sharedAutomaticResidual" if automatic else "sharedRanklessResidual"
    action = (
        f"def {action_name} (idx pivot : ℕ) (old : Array (List ℕ))\n"
        "    (seen : List ℕ) (count bits : ℕ) : List (Outcome × LocalWitness) :=\n"
        "  let layers := closingLayers old pivot (if old.size < 16 then 6 else 14)\n"
        f"  actionsWithResidual old pivot seen (fun j => {residual_name} idx pivot j old layers) count 0 bits"
    )
    source = source[:first] + action + source[following:]
    insert = source.index("end Erdos64BoundedCycles\n", source.index("theorem maskedRow_sound "))
    source = source[:insert] + body + "\n\n" + source[insert:]
    for distance in distances:
        name = "Erdos64BoundedCycles.LocalDistance" + str(distance)
        first = source.index("namespace " + name + "\n")
        following = source.index("end " + name + "\n", first)
        section = source[first:following]
        section = section.replace("sharedClosingActions " + ("true" if automatic else "false"), action_name)
        old = f"private abbrev Good (i : ℕ) := maskedRow db mask witness {distance} 21 i = true"
        if section.count(old) != 1:
            raise ValueError("missing original numerical goal")
        section = section.replace(old,
            f"private abbrev Good (i : ℕ) := pairedRow db mask {distance} 21 i (rowActions i) = true")
        step = f"  apply maskedRow_sound db mask witness encoded {distance} 21 i\n"
        if section.count(step) != 1:
            raise ValueError("missing original semantic bridge")
        section = section.replace(step, step +
            f"  apply pairedRow_sound db mask witness {distance} 21 i (rowActions i) rfl (fun _ => rfl)\n")
        source = source[:first] + section + source[following:]
    if len(distances) > 1:
        namespace = re.search(r"(?m)^namespace (OMA\.\S+)$", original_reduction)[1]
        for name in ("mark_two", "missing_neighbor"):
            first, following, old = declaration(source, name)
            _, _, known = declaration(original_reduction, name)
            if old != known:
                raise ValueError("the prerequisite theorem has a different definition: " + name)
            source = source[:first] + f"abbrev {name} := @{namespace}.{name}\n\n" + source[following:]
    return source


def build(worker, output):
    baseline = json.loads((worker / "checker/shared-masked-packet.json").read_bytes())
    expected = json.loads((worker / "checker/paired-packet.json").read_bytes())
    body = module_body(worker, "PairedRows")
    verified = {}
    with TemporaryDirectory() as temporary:
        scratch = Path(temporary)
        computed = build_shared(worker,scratch)
        for item in baseline["files"]:
            if computed[item["path"]] != {key:item[key] for key in ("bytes","sha256")}:
                raise ValueError("shared-layer source changed: " + item["path"])
        root_path = next(item["path"] for item in baseline["files"] if item["role"] == "original problem")
        root = (scratch / root_path).read_bytes().decode("utf-8")
        for item in expected["files"]:
            raw = (scratch / item["path"]).read_bytes()
            role = item["role"]
            if role == "distance six or greater":
                raw = render(raw.decode("utf-8"),list(range(6,10)),body,root).encode("utf-8")
            elif role.startswith("distance ") and role[-1].isdigit():
                raw = render(raw.decode("utf-8"),[int(role[-1])],body,root).encode("utf-8")
            digest = hashlib.sha256(raw).hexdigest()
            if len(raw) != item["bytes"] or digest != item["sha256"]:
                raise ValueError("sequential source changed: " + item["path"])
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
