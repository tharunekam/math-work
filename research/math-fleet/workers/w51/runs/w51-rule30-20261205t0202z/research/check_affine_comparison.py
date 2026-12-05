"""Check the proposed spatial mask against independently evolved Rule 210 rows."""
def advance(row, width):
    cells = [0] + row + [0]
    return [cells[j] ^ ((1 - cells[j+1]) & cells[j+2]) for j in range(width)]

def check(k):
    h = 2**k
    width = 2*h + 1
    row = [int(i == h) for i in range(width)]
    before = None
    for age in range(h-6):
        assert age == 0 or row[h] == 0
        if age == h-15:
            before = row[:]
        if age == h-7:
            break
        row = advance(row,width)
    assert before is not None
    for y in range(15,2*h-14):
        i = 2*h-y
        assert (row[i] != before[i]) == (y%32 in {7,9,15,17,23,25})
    return 2*h-29

if __name__ == "__main__":
    for k in range(4,10):
        print(f"k={k}: {check(k)} common-cone sites checked")
