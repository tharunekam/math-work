"""Exhaust every cycle partition for an 8-regular C4-free graph on 59 vertices."""
from collections import Counter
import json


def partitions(total, max_part):
    if total == 0:
        yield ()
        return
    for part in range(min(total, max_part), 2, -1):
        if total == part or total-part >= 3:
            for rest in partitions(total-part, part):
                yield (part,) + rest


def row_possible(lengths, i):
    a = lengths[i]
    target = a + 5
    mask = (1 << (target+1)) - 1
    dp = [1] + [0]*8
    for j, b in enumerate(lengths):
        following = [0]*9
        for x in range(min(8, b-int(i == j))+1):
            if a*x % b:
                continue
            y = a*x // b
            if (x > 1 and b % a != 0) or (y > 1 and a % b != 0):
                continue
            if i == j and a % 2 and (x % 2 or x > 2):
                continue
            for d in range(x, 9):
                following[d] |= (dp[d-x] << (x*y)) & mask
        dp = following
    return bool(dp[8] & (1 << target))


def run():
    cases = 0
    rejection = Counter()
    survivors = []
    for lengths in partitions(59, 59):
        cases += 1
        rank = 0
        for i, value in enumerate(lengths):
            if i and value == lengths[i-1]:
                continue
            rank += 1
            if not row_possible(lengths, i):
                rejection[rank] += 1
                break
        else:
            survivors.append(lengths)
    assert cases == 29269
    assert rejection == {1:29044, 2:182, 3:41, 4:2}
    assert not survivors
    print(json.dumps(dict(partitions=cases, rejections_by_distinct_length=rejection,
                          survivors=survivors), indent=2))


if __name__ == "__main__":
    run()
