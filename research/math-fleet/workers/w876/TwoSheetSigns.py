"""Check the two-sheet congruence systems arising from two finite CRT rulers."""

from itertools import combinations, combinations_with_replacement
from PhaseLiftExample import crt_ruler


def stage(q, old):
    v = q*(q-1)
    ruler = crt_ruler(q)
    removed = {r for a,b in combinations(old,2)
               for r in ruler if (r-(b-a)) % v in ruler}
    marks = sorted(ruler-removed)
    pair = {(marks[j]+marks[k]) % v: (j,k)
            for j,k in combinations_with_replacement(range(len(marks)),2)}
    assert len(pair) == len(marks)*(len(marks)+1)//2
    return v, marks, pair


def solve(old, v, marks, pair, shift):
    # Bit 0 is the right hand side. Bits i+1 are variable coefficients.
    equations, basis = [], {}
    for a in old:
        for i,r in enumerate(marks):
            edge = pair.get((a-shift+r) % v)
            if edge is None:
                continue
            j,k = edge
            delta = a-shift+r-marks[j]-marks[k]
            assert delta % v == 0
            rhs = 1 ^ (delta//v % 2)
            row = (1<<(i+1)) ^ (1<<(j+1)) ^ (1<<(k+1)) ^ rhs
            used = 1 << len(equations)
            equations.append(row)
            while row > 1:
                pivot = row.bit_length()-1
                if pivot not in basis:
                    basis[pivot] = row,used
                    break
                prior,certificate = basis[pivot]
                row ^= prior
                used ^= certificate
            if row == 1:
                # Independently replay the inconsistent subsystem, whose sum is 0=1.
                check = 0
                for index,equation in enumerate(equations):
                    if used >> index & 1:
                        check ^= equation
                assert check == 1
                return False

    assignment = 0
    for pivot,(row,_) in sorted(basis.items()):
        if ((assignment & row).bit_count() ^ row) & 1:
            assignment |= 1 << pivot
    lifted = {(shift+r+v*((assignment>>(i+1))&1))%(2*v) for i,r in enumerate(marks)}
    assert len(lifted) == len(marks)
    sums = {(u+w)%(2*v) for u,w in combinations_with_replacement(lifted,2)}
    assert all((a+b)%(2*v) not in sums for a in old for b in lifted)
    return True


def main():
    for q,old,expected in [(31,(1,2,4),197), (71,(1,2,4,8,16),0)]:
        assert len({a+b for a,b in combinations_with_replacement(old,2)}) == len(old)*(len(old)+1)//2
        v,marks,pair = stage(q,old)
        valid = sum(solve(old,v,marks,pair,m) for m in range(v))
        assert valid == expected
        print(f"q={q}, v={v}, labels={len(marks)}, admissible shifts={valid}/{v}")


if __name__ == "__main__":
    main()
