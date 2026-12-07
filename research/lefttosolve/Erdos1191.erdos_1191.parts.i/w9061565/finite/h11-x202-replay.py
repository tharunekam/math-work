"""Rebuild the x=202 finite ruler from a Ruzsa residue system and its recorded lifts."""

import argparse
import json
from pathlib import Path


def reconstruct(parameters):
    p = parameters["prime"]
    period = p * (p - 1)
    marks = list(parameters["exceptional_marks"])
    power = 1
    lifts = parameters["lifts_in_exponent_order"]
    if len(lifts) != p - 1:
        raise ValueError("One lift entry is needed for each exponent")
    for j, shifts in enumerate(lifts):
        # CRT representative congruent to j mod (p-1) and generator^j mod p.
        r = j + (p - 1) * ((j - power) % p)
        residue = (r * parameters["multiplier"] - parameters["rotation"]) % period
        if isinstance(shifts, int):
            shifts = [] if shifts == -1 else [shifts]
        for shift in shifts:
            if shift < 0:
                raise ValueError("Negative lift")
            marks.append(residue + shift * period)
        power = power * parameters["generator"] % p
    return sorted(marks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="?", type=Path,
                        default=Path(__file__).with_name("h11-x202-parameters.json"))
    for mark in reconstruct(json.loads(parser.parse_args().parameters.read_text())):
        print(mark)
