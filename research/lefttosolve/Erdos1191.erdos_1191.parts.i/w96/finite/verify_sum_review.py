"""Check the D2-H11 marks by streaming all sums in sorted order."""
import hashlib
import heapq
import json
import sys
from pathlib import Path

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def check_witness(path):
    data = path.read_bytes()
    w = json.loads(data)
    coeff, horizon, marks = w["coefficient"], w["horizon"], w["marks"]
    assert coeff == 2 and horizon == 11 and len(marks) == 2**horizon + 1
    assert all(type(x) is int for x in marks) and marks[0] == 0
    assert all(x < y for x, y in zip(marks, marks[1:]))
    caps = [[k, marks[1 << k], coeff * (k+1) * 4**k] for k in range(horizon+1)]
    assert all(mark <= cap for _, mark, cap in caps)

    # Row i contains a_i + a_j for every j >= i, including j = i.
    # Merging its sorted rows uses space linear in the number of marks.
    queue = [(x+x, i, i) for i, x in enumerate(marks)]
    heapq.heapify(queue)
    count, previous = 0, -1
    n = len(marks)
    while queue:
        total, i, j = queue[0]
        assert previous < total, (total, i, j)
        count += 1
        previous = total
        if j+1 < n:
            heapq.heapreplace(queue, (marks[i]+marks[j+1], i, j+1))
        else:
            heapq.heappop(queue)
    assert count == n*(n+1)//2 and previous == 2*marks[-1]
    return dict(witness_sha256=sha256(data), coefficient=coeff, horizon=horizon, marks=n,
                unordered_pair_sums_checked=count, diagonal_sums_included=n,
                repeated_sums=0, maximum_sum=previous, dyadic_caps=caps,
                final_cap_slack=caps[-1][2]-caps[-1][1])

if __name__ == "__main__":
    print(json.dumps(check_witness(Path(sys.argv[1])), indent=2))
