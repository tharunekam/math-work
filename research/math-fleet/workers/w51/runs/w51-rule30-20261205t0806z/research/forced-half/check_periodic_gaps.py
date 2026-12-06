"""Reconstruct time-periodic western profiles from their driver and boundary trace."""
import json


def column_pairs(p):
    width = 1 << p
    nxt = []
    for a in range(width):
        for b in range(width):
            rotated = (b >> 1) | ((b & 1) << (p - 1))
            c = rotated ^ (a | b)
            for t in range(p):
                west = (c >> t) & 1
                middle = (b >> t) & 1
                east = (a >> t) & 1
                assert (west ^ (middle | east)) == ((b >> ((t + 1) % p)) & 1)
            nxt.append(b * width + c)
    return nxt


def replay(p):
    width = 1 << p
    transition = column_pairs(p)
    maximum = -1
    witness = None
    profiles = transitions = 0
    for word in range(1, width):
        for trace in range(width):
            state = word * width + trace
            seen, bits = {}, []
            while state not in seen:
                seen[state] = len(bits)
                bits.append(state & 1)
                state = transition[state]
            n, begin = len(bits), seen[state]
            cycle = bits[begin:]
            assert any(cycle)
            run = 0
            for j, v in enumerate(bits + cycle):
                run = 0 if v else run + 1
                if run > maximum:
                    maximum = run
                    witness = dict(word=word, trace=trace, start=j - run + 1,
                                   period_start=begin, cycle=n - begin)
                assert run < (2*p - 1 if p >= 2 else 2)
            profiles += 1
            transitions += n
    return dict(p=p, profiles=profiles, column_pairs=transitions,
                maximum_white_run=maximum, witness=witness)


if __name__ == "__main__":
    print(json.dumps([replay(p) for p in range(1, 9)], indent=2))
