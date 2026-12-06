"""Check all nonwhite temporal clocks and all boundary profiles up through seven ticks."""
import json


def census(p, columns=50):
    mask = 2**p - 1
    max_white = 0
    visited = set()
    legal = 0
    for wall in range(1, mask + 1):
        shifted_wall = (wall >> 1) | ((wall & 1) << (p - 1))
        for boundary in range(mask + 1):
            legal += (wall & ~(boundary ^ shifted_wall)) == 0
            east, center = wall, boundary
            zeros = [0] * p
            for _ in range(columns):
                visited.add((east, center))
                for t in range(p):
                    zeros[t] = 0 if center >> t & 1 else zeros[t] + 1
                max_white = max(max_white, *zeros)
                shifted = (center >> 1) | ((center & 1) << (p - 1))
                west = shifted ^ (center | east)
                assert shifted == west ^ (center | east)
                east, center = center, west
    assert max_white < 2*p
    assert legal == 3**p - 2**p
    return {"p": p, "profiles": mask*(mask+1), "legal": legal,
            "distinct_pairs": len(visited), "largest_white_block_seen": max_white}


if __name__ == "__main__":
    print(json.dumps([census(p) for p in range(1, 8)], indent=2))
