"""Verify numeric ranking against every western row for all finite driver prefixes."""
import json
from collections import Counter
from check_forced_half import packed_tick


def check(K):
    tested = legal = 0
    classes = Counter()
    for word in range(1 << (K + 1)):
        phases = [(word >> t) & 1 for t in range(K + 1)]
        white = [i for i in range(K) if not phases[i]]
        by_code = {}
        for x in range(1 << K):
            y, code, count = x, 0, 0
            tested += 1
            for t in range(K):
                bit = y & 1
                if phases[t] and bit == phases[t+1]:
                    break
                if not phases[t]:
                    code |= bit << count
                    count += 1
                y = packed_tick(y, phases[t])
            else:
                assert code not in by_code
                by_code[code] = x
                legal += 1
        assert len(by_code) == 1 << len(white)
        classes[len(white)] += 1
        for code, expected in by_code.items():
            trace, rank = 0, 0
            for t in range(K):
                if phases[t]:
                    bit = 1 - phases[t+1]
                else:
                    bit = (code >> rank) & 1
                    rank += 1
                trace |= bit << t
            a, b, row = word, trace, 0
            for j in range(K):
                row |= (b & 1) << j
                a, b = b, (b >> 1) ^ (b | a)
            assert row == expected
    return dict(width=K, driver_extensions=1 << (K+1), tested_initials=tested,
                legal_initials=legal, white_tick_classes=dict(classes))


if __name__ == "__main__":
    print(json.dumps([check(K) for K in range(10)], indent=2))
