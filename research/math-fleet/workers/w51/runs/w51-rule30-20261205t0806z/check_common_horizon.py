"""Independent check using literal physical rows and both moving-left anchors."""

def physical_rows(horizon):
    row = 1 << horizon
    rows = [row]
    mask = (1 << (2 * horizon + 1)) - 1
    for _ in range(horizon):
        row = ((row << 1) ^ (row | (row >> 1))) & mask
        rows.append(row)
    return rows

def white_parity(rows, horizon, anchor, start, duration):
    parity = 0
    for s in range(duration):
        age = start+s
        site = anchor-age + 2*s+2
        parity ^= 1 ^ (rows[age] >> (horizon+site) & 1)
    return parity

def verify(k):
    horizon = 1<<k
    rows = physical_rows(horizon+1)
    offset = horizon+1
    comparisons = 0
    for age in range(1,k+1):
        center = rows[age] >> offset & 1
        for duration in range(horizon-age+1):
            lower = white_parity(rows,offset,age-2,age,duration)
            upper = white_parity(rows,offset,age,age+1,duration)
            endpoint = rows[age+duration] >> (offset+duration) & 1
            assert lower ^ upper == center ^ endpoint
            if age+duration==horizon:
                assert endpoint == 0 and lower ^ upper == center
            comparisons += 1
    return comparisons

if __name__ == "__main__":
    for k in range(1,9):
        print(k,verify(k))
