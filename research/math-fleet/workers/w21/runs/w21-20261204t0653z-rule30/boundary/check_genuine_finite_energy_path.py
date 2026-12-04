"""Two independent encodings of a genuine two-sided finite Rule30 orbit."""
import json
from hashlib import sha256


def main():
    western = 1040339709325262448634734442822280035
    width = western.bit_length()
    # No external wall: all strictly eastern cells are actually white at time zero.
    cells = {0} | {-i-1 for i in range(width) if (western >> i) & 1}
    packed = sum(1 << (i+width) for i in cells)
    white_west = western
    rows = []
    for t in range(25):
        assert packed == sum(1 << (i+width+t) for i in cells)
        west = sum(1 << (-i-1) for i in cells if i < 0)
        if t <= 23:
            assert (0 in cells) == (t % 2 == 0)
            assert west == white_west
        if t == 24:
            assert 0 not in cells  # first failure of the prescribed alternating phase
        if t == 8:
            assert west == 256*western+195
        rows.append(dict(age=t, center=int(0 in cells), east_one=int(1 in cells),
                         west=str(west), packed_sha256=sha256(str(packed).encode()).hexdigest()))
        cells = {i for i in range(min(cells)-1, max(cells)+2)
                 if (i-1 in cells) ^ ((i in cells) or (i+1 in cells))}
        packed = (packed << 2) ^ ((packed << 1) | packed)
        white_west = (white_west >> 1) ^ (white_west | (white_west << 1))
    print(json.dumps(dict(initial_center=1, initial_eastern_half="all white",
                          initial_west=str(western), first_non_alternating_age=24,
                          required_return_interval=[0,18], rows=rows,
                          singleton_initial_condition=False,
                          lean_checked_full_coupling=False), indent=2))


if __name__ == "__main__":
    main()
