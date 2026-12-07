"""Classify symmetric mod-4 square roots of the 4,060 connected cubic leaves.

Run: python cubic16_full_mod4.py connected-cubic16.g6
Input: nauty geng -cd3D3 16, in its default graph6 output order.
Dependencies: a C++20 compiler and Python 3. Place cubic16_mod4.py and
cubic16_mod4_filter.cpp beside this script.

M=3I+J-L. Stage 1 applies a polynomial-time necessary condition for
a symmetric root modulo 4 with even diagonal. If R is its parity
matrix, R has zero diagonal, commutes with L, and has even row parities.
On this linear space, append the second bit of each row weight to
the off-diagonal of R^2. Every coordinate of this map is quadratic
over F2. Its value on any R belongs to the span of the values on
basis vectors and sums of two distinct basis vectors. The target is
the off-diagonal of M followed by sixteen zeros, since the diagonal
of M is 4 and a square modulo 4 equals its argument's parity.

Stage 2 enumerates all binary roots on the candidates that pass the
sieve. The additional necessary linear equations diag(R M^j)=0
follow because odd powers of an alternating symmetric root are
alternating. Each surviving R must have every row weight 0 modulo 4.

Stage 3 writes a symmetric lift as S=R+2Z. With unrestricted symmetric
Z over F2, the exact condition S^2=M (mod 4) is the linear system
RZ+ZR=(M-R^2)/2 (mod 2). Checking inconsistency also yields the set
of coordinate equations whose sum reads 0=1.

A known host is used solely as a positive control, independently of
the exclusion proof. The census result concerns order 16 and connected
cubic leaves.
"""
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from cubic16_mod4 import exact_binary_roots, graph6, linear_system

EXPECTED_INPUT = "b3610f3eab739083ece9fc9c5d896708de5345b8b22104e13425bfcb88b9df5e"


def parity_target(leave):
    return [65535 ^ row ^ (1 << i) for i,row in enumerate(leave)]


def obstruction_to_lift(root, leave):
    n = len(root)
    pairs = list(combinations_with_replacement(range(n),2))
    slots = {pair:1 << t for t,pair in enumerate(pairs)}
    def slot(i,j):
        return slots[(min(i,j),max(i,j))]

    equations = []
    rhs = []
    for i,j in pairs:
        target = 4 if i == j else 1-((leave[i] >> j)&1)
        difference = target - (root[i] & root[j]).bit_count()
        assert difference % 2 == 0
        row = 0
        for h in range(n):
            if (root[i] >> h)&1:
                row ^= slot(h,j)
            if (root[j] >> h)&1:
                row ^= slot(i,h)
        equations.append(row)
        rhs.append((difference//2)%2)

    pivots = {}
    for index,(row,bit) in enumerate(zip(equations,rhs)):
        support = 1 << index
        while row:
            top = row.bit_length()-1
            if top not in pivots:
                pivots[top] = (row,bit,support)
                break
            eq,r,log = pivots[top]
            row ^= eq
            bit ^= r
            support ^= log
        if not row and bit:
            check_left = check_right = 0
            selected = []
            for i,coeff in enumerate(equations):
                if (support >> i)&1:
                    check_left ^= coeff
                    check_right ^= rhs[i]
                    selected.append(pairs[i])
            assert check_left == 0 and check_right == 1
            return selected
    return None


def exact_stages(code):
    leave = graph6(code)
    target = parity_target(leave)
    basis = linear_system(target)
    root_count = 0
    lift_tests = []
    for root in exact_binary_roots(basis,target):
        root_count += 1
        if any(row.bit_count()%4 for row in root):
            continue
        certificate = obstruction_to_lift(root,leave)
        assert certificate is not None
        lift_tests.append({"binary_root_rows":root,
                           "inconsistent_lift_equations":certificate})
    return {"graph6":code, "linear_dimension":len(basis), "binary_roots":root_count,
            "weight_mod4_survivors":len(lift_tests), "lift_tests":lift_tests}


def positive_control():
    host = graph6("O?AEB?oEAWIQagISCdCi?")
    assert all(row.bit_count() == 4 for row in host)
    leave = [0]*16
    for i in range(16):
        for j in range(i):
            intersection = (host[i] & host[j]).bit_count()
            assert intersection in (0,1)
            if not intersection:
                leave[i] |= 1 << j
                leave[j] |= 1 << i
    assert obstruction_to_lift(host,leave) is None
    bits = [(leave[i] >> j)&1 for j in range(16) for i in range(j)]
    code = "O"+"".join(chr(63+sum(t << (5-h) for h,t in enumerate(bits[k:k+6])))
                        for k in range(0,len(bits),6))
    assert graph6(code)==leave
    return code


def main(census):
    data = census.read_bytes()
    assert sha256(data).hexdigest()==EXPECTED_INPUT
    entries = data.decode("ascii").splitlines()
    assert len(entries)==len(set(entries))==4060
    source = Path(__file__).with_name("cubic16_mod4_filter.cpp")
    with TemporaryDirectory() as temporary:
        executable = Path(temporary)/"leave-filter"
        subprocess.run(["c++","-std=c++20","-O2",str(source),"-o",str(executable)],check=True)
        checked = subprocess.run([str(executable)],input=data,capture_output=True,check=True)
        stats = checked.stderr.decode("ascii").strip()
        assert stats == "tested 4060, mod2 span passes 943, mod4 span passes 8"
        residual = checked.stdout.decode("ascii").splitlines()
        assert len(residual)==8 and set(residual) <= set(entries)
        control = positive_control()
        check = subprocess.run([str(executable)],input=(control+"\n").encode("ascii"),
                               capture_output=True,check=True)
        assert check.stdout.decode("ascii").splitlines()==[control]
    cases = [exact_stages(code) for code in residual]
    assert sum(c["weight_mod4_survivors"] for c in cases)==2
    print(json.dumps({"census_sha256":EXPECTED_INPUT, "connected_cubic_leaves":4060,
                      "mod2_span_survivors":943, "mod4_span_survivors":8,
                      "actual_mod4_survivors":0, "positive_control_leave":control,
                      "residual_cases":cases},indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
