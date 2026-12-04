"""Independent exact-sum bitset DP for protected nonadjacent positive digits."""
from math import ceil


REV_BYTE = bytes(int(f"{i:08b}"[::-1],2) for i in range(256))


def reverse_low_bits(word, size):
    if size < 8:
        return int(f"{word:0{size}b}"[::-1],2)
    raw = word.to_bytes(size//8, "little")
    return int.from_bytes(raw.translate(REV_BYTE)[::-1], "little")


def masks(width, budget, separated):
    U = 1 << width
    origin = 2 * U
    # Values are complete bitsets of signed sums at exactly (p,n) terms.
    # A last-positive flag rules out an adjacent positive at the next bit.
    states = {(0,0,False): 1 << origin}
    for e in range(width+1):
        step = 1 << e
        out = {}
        for (p,n,last), values in states.items():
            key = (p,n,False)
            out[key] = out.get(key,0) | values
            if n < budget:
                key = (p,n+1,False)
                out[key] = out.get(key,0) | (values >> step)
            if p < budget and (not separated or not last):
                key = (p+1,n,separated)
                out[key] = out.get(key,0) | (values << step)
        states = out
    target = (1 << U)-1
    layers = [0]*(budget+1)
    for (p,n,_), values in states.items():
        if separated and p<n:
            continue
        # Choose the designation after the target d is known. A
        # protected negative sign is a protected positive sign at -d.
        positive = (values >> origin) & target
        if separated:
            negative = (values >> (origin-U+1)) & target
            positive |= reverse_low_bits(negative,U)
        layers[max(p,n)] |= positive
    for j in range(1,budget+1):
        layers[j] |= layers[j-1]
    assert layers[-1].bit_count() == U
    return layers


def main():
    total = 0
    tests = 0
    for l in range(1,21):
        # We also check complete coverage at this budget, so each
        # smaller-target minimum radius is tested without an assumption.
        budget = ceil(l/4)+2
        ordinary = masks(l,budget,False)
        protected = masks(l,budget,True)
        for m in range(budget+1):
            diff = ordinary[m]^protected[m]
            assert not diff, (l,m,(diff & -diff).bit_length()-1)
            tests += 1
        total += (1<<l)-1
    print(f"{tests} exact budget layers matched at widths 1 through 20 for {total} positive targets.")


if __name__=="__main__":
    main()
