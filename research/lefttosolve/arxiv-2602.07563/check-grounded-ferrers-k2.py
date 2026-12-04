"""Compare two independent two-mark transforms of the optimum size-two edge vector.

Run with Python 3 and SymPy. Parameters m,n are integers at least two. The
symbolic rational identity also covers the saturated endpoint m=n=2. Marks
are x,y on a uniform labeling of the selected edges. It suffices to derive
the formulas at x,y<0, where every exponential integral is finite.
"""

import sympy as sp


def main():
    m, n, x, y = sp.symbols("m n x y")
    row_rate = n - 1
    column_rate = m - 1
    interior_rate = row_rate * column_rate

    # Subtract the global minimum L at (1,1). All remaining entries are
    # independent exponentials. A,B,D are the residual minima of its row,
    # its column, and the interior, respectively. The two winning edge costs
    # are (L,L+D) when D <= A+B, and (L+A,L+B) otherwise.
    def direct_ordered(first_mark, second_mark):
        rate = interior_rate - second_mark
        direct = interior_rate / rate * (
            1 - row_rate * column_rate / ((row_rate + rate) * (column_rate + rate))
        )
        split = (
            row_rate / (row_rate + interior_rate - first_mark)
            * column_rate / (column_rate + interior_rate - second_mark)
        )
        return direct + split

    minimum_transform = m * n / (m * n - x - y)
    physical = minimum_transform * (direct_ordered(x, y) + direct_ordered(y, x)) / 2

    # The proposed conditional-edge law in the physical cost coordinate:
    # stage 1 has tag death rate m-1 and horizon rate (m-1)(n-1).
    # Stage 2 has rate m for each active tag, and final censor rate m(n-2).
    # With one tag in the last stage, its first event ends its contribution.
    def last_single(mark):
        return m * (n - 1) / (m * (n - 1) - mark)

    last_both = m * ((n - 2) + last_single(x) + last_single(y)) / (m * n - x - y)

    def queue_ordered(first_mark, second_mark):
        return (
            (m - 1) * (last_single(second_mark) + (n - 1) * last_both)
            / ((m - 1) * n - first_mark)
        )

    queue = (queue_ordered(x, y) + queue_ordered(y, x)) / 2
    difference = sp.factor(sp.together(physical - queue))
    assert difference == 0, difference
    print("Exact physical - tagged queue transform:", difference)


if __name__ == "__main__":
    main()
