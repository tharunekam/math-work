"""Independent size-five verifier. No imports from the equation-(41) verifier."""
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import re


def queue_cayley_value(k,m,n,z):
    """Backward first-event recurrence in birth count i and death count j."""
    table = {}
    denominator = 1
    for i in range(k,0,-1):
        h = n-k+i
        table[i,i] = table.get((i+1,i), 1)
        for j in range(i-1,-1,-1):
            factor = k*(m-j)*h*(z+1) - (i-j)*m*n*(z-1)
            numerator = k*h*(z+1)*((m-i)*table.get((i+1,j),1)+(i-j)*table[i,j+1])
            table[i,j] = Fraction(numerator, factor)
            denominator *= factor
    result = table[1,0]*denominator / ((m*n*(z+1))**k)
    assert result.denominator == 1
    return result.numerator


def interpolate_z(values):
    """Convert Newton interpolation at consecutive integers to descending powers."""
    d = len(values)-1
    answer = [0]*(d+1)
    falling = [1]
    for r in range(d+1):
        fraction = Fraction(values[0],factorial(r))
        for j, p in enumerate(falling):
            answer[j] += p*fraction
        falling = [a-r*b for a,b in zip([0]+falling, falling+[0])]
        values = [b-a for a,b in zip(values,values[1:])]
    assert all(x.denominator == 1 for x in answer)
    return list(reversed([int(x) for x in answer]))


def bareiss_minors(coefficients):
    d = len(coefficients)-1
    mat = [[coefficients[2*j-i] if 0 <= 2*j-i <= d else 0
            for j in range(1,d+1)] for i in range(1,d+1)]
    values = [coefficients[0]]
    previous = 1
    for pivot_index in range(d):
        pivot = mat[pivot_index][pivot_index]
        assert pivot > 0
        values.append(pivot)
        for i in range(pivot_index+1,d):
            for j in range(pivot_index+1,d):
                q,r = divmod(pivot*mat[i][j] - mat[i][pivot_index]*mat[pivot_index][j],
                             previous)
                assert r == 0
                mat[i][j] = q
        previous = pivot
    return values


def forward_difference_table(row):
    result = []
    for r in range(len(row)):
        result.append(row[0])
        row = [row[i+1]-row[i] for i in range(len(row)-1)]
    return result


def certify(k=5):
    d = k*(k-1)//2
    bounds = [d]+[d*r for r in range(1,d+1)]
    tables = [[[0]*(b+1) for _ in range(b+1)] for b in bounds]
    # Evaluate every ordered pair directly, including both parameter orders.
    for i in range(d*d+1):
        for j in range(d*d+1):
            values = [queue_cayley_value(k,k+i,k+j,z) for z in range(d+2)]
            a = interpolate_z(values[:-1])
            assert values[-1] == sum(v*(d+1)**(d-r) for r,v in enumerate(a))
            for bound, table, v in zip(bounds,tables,bareiss_minors(a)):
                if max(i,j) <= bound:
                    table[i][j] = v
    expected = Path(__file__).with_name('fixed_size_hurwitz.txt').read_text().splitlines()
    expected = [re.search(r'sha256=(\w+)',line)[1] for line in expected
                if line.startswith(f'k={k} ')]
    assert len(expected) == len(tables)
    for r,table in enumerate(tables):
        rows = [forward_difference_table(row) for row in table]
        h = sha256()
        for col in zip(*rows):
            for v in forward_difference_table(list(col)):
                assert v > 0
                octets = v.to_bytes((v.bit_length()+7)//8, 'big')
                h.update(len(octets).to_bytes(4,'big') + octets)
        assert h.hexdigest() == expected[r]
        print(f'k={k} table={r} positive entries={len(table)**2} sha256={h.hexdigest()}',
              flush=True)
    print(f'All {(d*d+1)**2} ordered parameter pairs independently evaluated '
          'by backward queue recurrence and Bareiss. All hashes agree.')


if __name__ == '__main__':
    certify()
