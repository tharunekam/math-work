"""Integer support and mixed-codegree arithmetic for the H18 boundary."""
from math import comb
import json


def main():
    support = []
    for ordinary_high in range(7):
        for high_support in range(ordinary_high+1):
            for low_support in range(11-high_support):
                if low_support > 15-ordinary_high:
                    continue
                if comb(high_support,3)+low_support<18:
                    continue
                support.append((ordinary_high,high_support,low_support))
    assert support and all(a==6 and b==6 and c<=4 for a,b,c in support)
    count = 0
    possible_scores = {}
    for _, _, low_support in support:
        for one in range(5):
            for two in range(3):
                for three in range(2):
                    if one+2*two+3*three != low_support:
                        continue
                    pure_high = 18-one-two-three
                    assert pure_high>=14 and pure_high-comb(5,3)>=4
                    high_edges = comb(6,3)-pure_high
                    low_edges = [48,50][three]
                    score = high_edges+low_edges
                    possible_scores[three]=max(possible_scores.get(three,0),score)
                    count+=1
    assert 272-6*9*8//2==56
    assert possible_scores=={0:54,1:54}
    print(json.dumps({"support_profiles_checked":support,"hole_profiles_checked":count,
                      "max_internal_ordinary_by_number_of_low_holes":possible_scores,
                      "minimum_internal_ordinary_from_mixed_codegrees":56},indent=2))


if __name__=="__main__":
    main()
