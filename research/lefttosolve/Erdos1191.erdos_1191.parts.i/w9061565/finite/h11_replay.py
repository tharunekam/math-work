from collections.abc import Iterable
import argparse
import json
from pathlib import Path


def reconstruct(params: dict) -> list[int]:
    prime = params["prime"]
    period = prime * (prime - 1)
    limit = params["limit"]
    target_count = params["firstPassStop"]
    occupied = bytearray((2 * limit) // 8 + 1)
    marks = []

    def insert(value: int) -> bool:
        double = 2 * value
        if occupied[double // 8] & (1 << (double % 8)):
            return False
        for mark in marks:
            total = value + mark
            if occupied[total // 8] & (1 << (total % 8)):
                return False
        for mark in marks:
            total = value + mark
            occupied[total // 8] |= 1 << (total % 8)
        occupied[double // 8] |= 1 << (double % 8)
        marks.append(value)
        return True

    for mark in params["seed"]:
        if not insert(mark):
            raise ValueError(f"Incompatible seed mark {mark}")

    residues = []
    power = 1
    for index in range(prime - 1):
        residue = index + (prime - 1) * ((index - power) % prime)
        residues.append((residue * params["multiplier"] - params["rotation"]) % period)
        power = power * params["generator"] % prime
    residues.sort()

    def lifts(stop: int) -> Iterable[tuple[int, int]]:
        for shift in range(0, stop + 1, period):
            for index, residue in enumerate(residues):
                value = shift + residue
                if value > stop:
                    break
                yield index, value

    used = set()
    for index, value in lifts(limit):
        if index not in used and insert(value):
            used.add(index)
            if len(marks) == target_count:
                break
    if len(marks) != target_count:
        raise ValueError("First pass did not reach the requested number of marks")

    last = max(marks)
    for _, value in lifts(last):
        insert(value)
    return sorted(marks)[:target_count]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Reconstruct the horizon-eleven Sidon ruler")
    parser.add_argument("parameters", type=Path)
    args = parser.parse_args()
    for coordinate in reconstruct(json.loads(args.parameters.read_text())):
        print(coordinate)
