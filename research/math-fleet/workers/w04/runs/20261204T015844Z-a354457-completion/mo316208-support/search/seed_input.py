from three_bridge import derive_slots, frozen_seed
row, _ = frozen_seed()
outs, ins = derive_slots(row)
print(row['C'], len(outs), len(ins), len(row['edges']))
print(*outs)
print(*ins)
for edge in row['edges']:
    print(*edge)
