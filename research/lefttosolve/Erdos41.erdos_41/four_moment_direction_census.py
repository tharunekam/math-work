"""Enumerate every exceptional quadratic-cubic projection of four-sums."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd
import json

ROWS = {
    "depth19_optimal_prescribed_seven": [0,3,8,26,43,107,210,375,506,571,723,1543,1833,2474,3049,3750,4539,5329,6169],
    "depth20_upper": [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722],
}


def census(row):
    triples = [sum(t) for t in combinations_with_replacement(row, 3)]
    assert len(triples) == len(set(triples))
    clouds = defaultdict(set)
    count = 0
    for t in combinations_with_replacement(row, 4):
        count += 1
        clouds[sum(t)].add((sum(a*a for a in t), sum(a**3 for a in t)))
    total = sum(map(len, clouds.values()))
    square = sum(len(points)**2 for points in clouds.values())
    losses = Counter()
    for points in clouds.values():
        labels = sorted(points)
        classes = defaultdict(dict)
        for (i,(x,y)), (j,(u,v)) in combinations(enumerate(labels),2):
            # The integral normal is (y-v, u-x), up to sign and gcd.
            a,b = y-v,u-x
            g = gcd(a,b)
            a,b = a//g,b//g
            if a<0 or (a==0 and b<0):
                a,b=-a,-b
            level = a*x+b*y
            group = classes[a,b].setdefault(level,set())
            group.update((i,j))
        for direction, fibres in classes.items():
            losses[direction] += sum(len(group)-1 for group in fibres.values())
    top = sorted(losses.items(),key=lambda item:(-item[1],item[0]))[:10]
    return {
        "row":row, "four_multisets":count, "joint_labels":total,
        "physical_fibres":len(clouds), "largest_joint_fibre":max(map(len,clouds.values())),
        "effective_fibre_size":str(Fraction(square,total)), "exceptional_directions":len(losses),
        "all_projection_loss_frequencies":dict(sorted(Counter(losses.values()).items())),
        "ten_largest_losses":[{"normal":v,"loss":s,"marked_four_sums":total-s} for v,s in top],
        "quadratic_marked_four_sums":total-losses[1,0],
        "cubic_marked_four_sums":total-losses[0,1],
    }


if __name__ == "__main__":
    print(json.dumps({name:census(row) for name,row in ROWS.items()},indent=2))
