from itertools import product

def check(histogram):
    size = len(histogram)
    mass = sum(histogram)
    energy = sum(x*x for x in histogram)
    correlations = [sum(x*y for x,y in zip(histogram,histogram[d:])) for d in range(size)]
    total = 0
    for s in range(1,size):
        for t in range(1,size-s):
            ambient = size+s+t
            overlap = correlations[s]+correlations[t]+correlations[s+t]
            assert 9*mass**2 <= ambient*(3*energy+2*overlap)
            total += 1
    return total

total = sum(check(histogram) for j in range(1,9) for histogram in product(range(3),repeat=j))
print(f"All {total} noncyclic histogram/shift-triple cases passed.")
