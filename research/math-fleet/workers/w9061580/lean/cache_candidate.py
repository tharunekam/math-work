"""Materialize the valid input clauses used by the certificate, in 512-row kernel-checked trees."""

import argparse
import base64
from pathlib import Path


HERE = Path(__file__).resolve().parent
FIRST = 19658
WIDTH = 512


def masks_for_prefix(count):
    raw = base64.b64decode((HERE.parent / "sat/h1-15-fixed-small.res.b64").read_bytes())
    masks = [0] * ((FIRST + WIDTH - 1) // WIDTH)
    off = 0
    for _ in range(count):
        nparents, nweak = raw[off:off + 2]
        off += 2
        for k in range(nparents):
            i = int.from_bytes(raw[off + 2 * k:off + 2 * k + 2], "little")
            if i < FIRST:
                masks[i // WIDTH] |= 1 << (i % WIDTH)
        off += 2 * (nparents + nweak)
    return masks


def replace_base(source, count):
    masks = masks_for_prefix(count)
    engine = (HERE / "BaseCache.lean.inc").read_text()
    names = []
    for q, mask in enumerate(masks):
        if not mask:
            names.append("blankRack")
            continue
        name = f"rack{q}"
        engine += "set_option maxHeartbeats 0 in\n"
        engine += f"private def {name} := makeRack {WIDTH*q} {hex(mask)} (by\n"
        engine += "  apply Subtype.mk\n  conv => rhs; reduce)\n"
        names.append(name)
    width = WIDTH
    names.extend(["blankRack"] * ((1 << (len(names) - 1).bit_length()) - len(names)))
    while len(names) > 1:
        names = [
            "blankRack" if lo == hi == "blankRack" else f"(joinRack {width} {lo} {hi})"
            for lo, hi in zip(names[::2], names[1::2])
        ]
        width *= 2
    engine += "\nprivate def bank := " + names[0] + "\n"
    engine += "private def cachedOriginal (i : Nat) := rackRead bank.value i\n"
    engine += "private theorem cachedOriginal_sound {v} (h : ∀ j, (indexClause j).Holds v) (i : Nat) :\n"
    engine += "    (cachedOriginal i).Holds v := rackRead_sound _ (bank.sound v h) _\n\n"
    anchor = "private def AllRows"
    if anchor not in source:
        raise ValueError("This source lacks the directly indexed archive")
    output = source.replace(anchor, engine + anchor, 1)
    output = output.replace("⟨19658, indexClause, fun _ h => h⟩", "⟨19658, cachedOriginal, fun _ h => cachedOriginal_sound h⟩")
    output = output.replace("if i < 19658 then indexClause i else if", "if i < 19658 then cachedOriginal i else if")
    output = output.replace("unfold archiveRead\n  split\n  · exact h i", "unfold archiveRead\n  split\n  · exact cachedOriginal_sound h i")
    return output, sum(m.bit_count() for m in masks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prefix", type=int, default=5484)
    a = parser.parse_args()
    if a.prefix < 1 or a.prefix > 5484:
        parser.error("Invalid prefix size")
    text, live = replace_base(a.input.read_text(), a.prefix)
    a.output.write_text(text)
    print(f"{live} cached original clauses, {len(text.encode())} bytes")
