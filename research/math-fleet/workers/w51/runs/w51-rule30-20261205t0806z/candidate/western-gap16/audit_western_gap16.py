"""Check the period-16 frontier against independent full-line singleton dynamics."""
from hashlib import sha256
import json

spacing = 16
age = 87867
time = 117324
onset = 29466
bound = time + 2 * spacing
origin = bound + 2
row = 1 << origin
mask = (1 << (age + 1)) - 1
snapshots = {}
ages = (3,8,29,400)
distances = [onset-1, onset-1+spacing, onset, onset+spacing]
records = {d:bytearray(age + 1) for d in distances}
phase = {d:[] for d in range(onset,onset+spacing)}
for t in range(bound + 1):
    if t in (time, time+spacing, time+2*spacing):
        snapshots[t] = (row >> (origin - t)) & mask
    for d,record in records.items():
        r = t-d
        if 0 <= r <= age:
            record[r] = (row >> (origin-d)) & 1
    if onset <= t <= onset+spacing+400:
        for r in ages:
            if t-r in phase:
                phase[t-r].append((row>>(origin-(t-r)))&1)
    row = (row << 1) ^ (row | (row >> 1))
a,b,c = (snapshots[t] for t in (time,time+spacing,time+2*spacing))
assert a ^ b == 1 << age and a == c
def first(d):
    x, y = records[d], records[d+spacing]
    return next(i for i in range(age+1) if x[i] != y[i])
assert first(onset-1) == 87843 and first(onset) == age
codes = [sum(v<<k for k,v in enumerate(phase[d])) for d in range(onset,onset+spacing)]
assert all(len(x)==4 for x in phase.values()) and sorted(codes)==list(range(16))
raw = (age+8)//8
print(json.dumps({"spacing":spacing,"first_escaping_diagonal":age,"window_bits":age+1,
    "full_line_reference_time":time, "full_line_end_time":bound,"checks":{
    "single_flipped_coordinate": (a^b).bit_length()-1,"same_after_32":a==c,
    "reference_word_sha256":sha256(a.to_bytes(raw,"little")).hexdigest(),
    "phase_word_sha256":sha256(b.to_bytes(raw,"little")).hexdigest()},
    "last_smaller_first_age":first(onset-1),"last_smaller_distance":onset-1,
    "first_longest_distance":onset,"phase_reading_ages":list(ages),"sixteen_phase_codes":codes,
    "distinct_records_through_age_87866_if_certified":onset+spacing,
    "receipt_type":"integer and Boolean replay; Lean kernel validation pending"},indent=2))
