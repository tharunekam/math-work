"""Check the first 38-label residual and search its exact 376-square packing."""
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "sequence-pair" / "fit38.py"

def check_partial(rows, side, expected):
    if sorted(row[0] for row in rows) != sorted(expected):
        raise ValueError("unexpected labels")
    cells = bytearray(side * side)
    for k, x, y, w, h in rows:
        if sorted((w, h)) != [k, k + 1] or min(x, y) < 0 or x + w > side or y + h > side:
            raise ValueError("invalid tile bounds or orientation")
        for j in range(y, y + h):
            start = j * side + x
            if any(cells[start:start + w]):
                raise ValueError("tile overlap")
            cells[start:start + w] = bytes([1]) * w
    return sum(cells)

def main():
    spec = importlib.util.spec_from_file_location("w101_exact_packing", MODEL)
    model = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(model)
    data = json.loads((HERE / "input.json").read_text())
    out = HERE / "results"
    out.mkdir(exist_ok=True)
    control = [[9,0,0,9,10], [6,0,10,7,6], [5,7,10,5,6], [4,12,11,4,5],
               [3,12,8,4,3], [2,9,8,3,2], [7,9,0,7,8]]
    if not model.solve(control, 16, 40, 1).get("board"):
        raise RuntimeError("failed to recover the established positive 16-square control")
    universe = set(range(1, 101))
    for rows, side in ((data["first"], 350), (data["second"], 282)):
        keys = [row[0] for row in rows]
        model.validate(rows, side, keys)
        if len(keys) != len(set(keys)) or not set(keys) <= universe:
            raise ValueError("the two source boards share a tile")
        universe.difference_update(keys)
    mask = sum(1 << (k-1) for k in universe)
    if format(mask, "x") != data["partialMask"] or len(universe) != 38:
        raise ValueError("wrong registered alternative")
    compact = data["compact"]["tiles"]
    if check_partial(compact, 379, universe) != 376 ** 2:
        raise ValueError("wrong compact hint area")
    near = data["partial"]
    check_partial(near, 376, universe - {data["missing"]})
    if data["missingHint"][0] != data["missing"]:
        raise ValueError("wrong missing tile hint")
    trials = [(near + [data["missingHint"]], 100, 300), (compact, None, 1500)]
    outcomes = []
    for hint, radius, seconds in trials:
        answer = model.solve(hint, 376, seconds, 4, radius)
        outcomes.append(answer)
        (out / "outcomes.json").write_text(json.dumps(outcomes, indent=2) + "\n")
        if "board" in answer:
            model.validate(answer["board"], 376, sorted(universe))
            solution = [data["first"], data["second"], answer["board"]]
            (out / "complete-prefix.json").write_text(json.dumps(solution) + "\n")
            break

if __name__ == "__main__":
    main()
