"""Solve the complete 25-tile square left by the pinned mixed-contact 58-square."""

import argparse
import importlib.util
import json
from pathlib import Path


def load_model(path):
    spec = importlib.util.spec_from_file_location("w101_unrestricted_packing", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("model", type=Path)
    parser.add_argument("anchors", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    data = json.loads(Path(__file__).with_name("case.json").read_text())
    model = load_model(args.model)
    originals = json.loads(args.anchors.read_text())["boards"]
    original = [rows for mask, side, rows in originals if mask == data["smallMask"] and side == 58]
    if len(original) != 1 or sorted(original[0]) != data["small"]:
        raise ValueError("source rectangle mismatch")
    small = data["small"]
    small_labels = [row[0] for row in small]
    left = sorted(set(range(1,40)).difference(small_labels))
    if left != data["residual"] or sum(1 << (k-1) for k in left) != int(data["largeMask"],16):
        raise ValueError("residual labels")
    if sum(k*(k+1) for k in left) != 134**2:
        raise ValueError("residual area")
    model.validate(small, 58, small_labels)
    hint = data["hint134"]
    if sorted(row[0] for row in hint) != left:
        raise ValueError("hint label mismatch")
    for k,x,y,w,h in hint:
        if sorted((w,h)) != [k,k+1] or min(x,y)<0 or x+w>134 or y+h>134:
            raise ValueError("hint geometry")
    positive = model.solve(small,58,60,1)
    if "board" not in positive:
        raise RuntimeError("independent positive control was not recovered")
    model.validate(positive["board"],58,small_labels)
    write(args.out / "positive58.json", positive)
    result = model.solve(hint,134,2400,4,radius=None)
    write(args.out / "unrestricted134.json", result)
    if "board" in result:
        model.validate(result["board"],134,left)
        write(args.out / "full-witness.json", {"prefix":39,"sides":[58,134],"boards":[small,result["board"]]})
    elif result["status"] not in ("UNKNOWN","INFEASIBLE"):
        raise RuntimeError("unexpected solver outcome: " + result["status"])


if __name__ == "__main__":
    main()
