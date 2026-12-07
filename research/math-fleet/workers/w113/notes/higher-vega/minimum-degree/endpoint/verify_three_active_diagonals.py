"""Exact finite checks of the all-active cumulative inequality relaxation."""
import json


def check_word(t, h, word):
    c = [0, 0, 0]
    residual = []
    for i in word:
        j, k = (i+1) % 3, (i+2) % 3
        slack = c[j]-c[k] - (h+t[j]-t[i])
        assert slack >= 0
        residual.append(slack)
        c[i] += 1
        assert c[i] <= t[i]+h
    assert c == [a+h for a in t]
    return residual


def feasible(t, h):
    ends = tuple(a+h for a in t)
    points = {(0,0,0)}
    for _ in range(sum(ends)):
        nxt = set()
        for c in points:
            for i in range(3):
                j, k = (i+1) % 3, (i+2) % 3
                if c[i] < ends[i] and c[j]-c[k] >= h+t[j]-t[i]:
                    n = list(c)
                    n[i] += 1
                    nxt.add(tuple(n))
        points = nxt
        if not points:
            return False
    return ends in points


def main():
    t, h = (2,2,3), 1
    word = [2,2,1,1,1,0,0,0,2,2]
    proof = check_word(t,h,word)
    checked = found = 0
    for h in (1,2,3):
        for a in range(1,8):
            for b in range(1,8):
                for c in range(1,8):
                    checked += 1
                    if feasible((a,b,c),h):
                        found += 1
                        assert min(a,b,c) >= 2*h
                        assert max(a,b,c)-min(a,b,c) >= h
                        assert a+b+c >= 7*h
    print(json.dumps({"exact_word_steps":word,"weak_example_t_in_h_units":list(t),
                      "weak_example_integer_slacks":proof,"small_integer_profiles":checked,
                      "small_profile_feasible_states":found},indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
