"""Rebuild the physical W101 universe and designated new inventories through label 160."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
UPPER = 1 << 160


def read_json(path):
    return json.loads(path.read_text())


def integers(data):
    value = shift = 0
    for byte in data:
        value |= (byte & 127) << shift
        if byte & 128:
            shift += 7
        else:
            yield value
            value = shift = 0
    if shift:
        raise ValueError("truncated unsigned integer")


def decode_records(path):
    index_path = path.parent / "rule-index.json"
    if path.parent.name == "high-prefix":
        index_path = path.parent.parent / "rule-index.json"
    rules = read_json(index_path)["rules"]
    record = read_json(path)
    data = base64.b64decode(record["encoded"], validate=True)
    if hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise ValueError(f"invalid recipe digest at {path}")
    stream = iter(integers(data))
    source = count = 0
    for delta in stream:
        source += delta
        for _ in range(next(stream)):
            k, value = rules[next(stream)]
            bit, child = 1 << (k - 1), int(value, 16)
            if not source & bit or child >= bit or (source ^ bit) & child:
                raise ValueError("invalid certificate replacement")
            yield (source ^ bit) | child
            count += 1
    if count != record["rows"]:
        raise ValueError("unexpected number of decoded rows")


def read_expanded():
    base = run_path(str(HERE / "portable_census.py"))
    all_masks = {m for m in base["read_masks"]() if m < UPPER}

    def add_rows(rows):
        all_masks.update(int(r[0], 16) for r in rows if int(r[0], 16) < UPPER)

    for filename in ("mixed-anchors-16.json", "additional-small-rotations.json"):
        add_rows(read_json(HERE / filename)["boards"])
    add_rows(read_json(HERE / "mixed-prefix-closures-and-next-145.json")["secondPass"]["boards"])
    for i in range(8, 24):
        add_rows(read_json(HERE / "extra-contact-templates" / f"{i:02}.json")["boards"])
    peer = HERE.parent / "prefix-macro" / "affine-rectangles"
    for filename in ("compound-squares", "pinwheel-squares", "harvested-39", "nested-pinwheels"):
        add_rows([[r["mask"]] for r in read_json(peer / (filename + ".json"))["squares"]])
    for filename in ("global-substitution-closure-through52", "global-substitution-closure-through80"):
        add_rows(read_json(HERE / (filename + ".json"))["novel"])
    add_rows(read_json(HERE / "apply-new-54-rule.json")["rows"])
    panel = read_json(HERE / "panel-closure52" / "joined-families.json")
    add_rows([[m] for m in panel["upToTwoFixedThrough160"]["novelAnchors"]])
    add_rows(read_json(HERE / "compound-panel-splices-through52.json")["rows"])
    further = read_json(HERE / "general-panel-through80-a.json")
    for key in ("onePiece", "twoPiece"):
        add_rows(further[key]["rows"])

    refinement = HERE / "panel-refinements"
    for filename in ("first162-through80", "additional2807-through80", "all2969-through100"):
        all_masks.update(decode_records(refinement / (filename + ".json")))
    target = set()
    for filename in sorted((refinement / "high-prefix").glob("parents-*.json")):
        target.update(decode_records(filename))
    if len(target) != 221165:
        raise ValueError("incomplete high-prefix inputs")
    all_masks.update(target)
    if len(all_masks) != 1726048:
        raise ValueError("historical physical universe differs")
    membership = read_json(HERE / "transverse-joined-123.json")["membership"]
    target.update(int(h, 16) for h, presence in membership if presence == "novel")
    target.update(decode_records(HERE / "transverse-refinements" / "single-replacements.json"))
    all_masks.update(target)
    if len(all_masks) != 1809513 or len(target) != 304630:
        raise ValueError("expanded physical universe differs")
    return base["encode"], all_masks, target


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("universe", type=Path)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    encode, all_masks, targets = read_expanded()
    args.universe.write_bytes(encode(all_masks))
    args.target.write_bytes(encode(targets))
