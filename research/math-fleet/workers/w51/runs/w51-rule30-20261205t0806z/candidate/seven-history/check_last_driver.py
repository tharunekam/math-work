"""Independently count every prior occurrence of the last ambiguous driver."""
import json

N, W = 14, 8198
rows=[1]
for _ in range(3934):
    x=rows[-1]
    rows.append((x<<2)^((x<<1)|x))
total=ticks=0
first=latest=None
final={}
for A in range(3921):
    # Position j represents the physical column j-A-17.
    locations=(1<<(2*A+36))-1
    for k in range(N):
        active=rows[A+k]<<(17-k)
        locations &= active if (W>>k)&1 else ~active
    if not locations:
        continue
    pos=(locations & -locations).bit_length()-1-A-17
    row=rows[A+14]
    if A<3920:
        assert not locations & ((row<<2)|(row<<1))
        assert locations & row == locations
        total+=locations.bit_count()
        ticks+=1
        first=first or [A,pos]
        latest=[A,pos]
    else:
        for value in range(8):
            site=locations
            for k in range(3):
                active=row<<(2-k)
                site &= active if (value>>k)&1 else ~active
            if site:
                final[value]=[site.bit_count(),(site & -site).bit_length()-1-A-17]
assert (total,ticks,first,latest,final)==(1345,1066,[115,4],[3917,-3788],{2:[1,504]})
print(json.dumps({'prior_history_occurrences':total,'prior_starting_times':ticks,
    'earliest':first,'last_prior':latest,'boundary_outputs':final},sort_keys=True))
