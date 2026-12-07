"""Minimum first-seven representation slack over dominance-compatible pair orders."""
from itertools import combinations
import json

state_cost = {(): 0}
result = []
for level in range(7):
    next_cost = {}
    for lengths, cost in state_cost.items():
        rows = list(range(len(lengths)))
        corners = [i for i in rows if i == 0 or lengths[i-1] >= lengths[i]+2]
        new_diagonal = not lengths or lengths[-1] >= 2
        for n in range(min(3, len(corners))+1):
            for selected in combinations(corners, n):
                for diagonal in range(1+int(new_diagonal)):
                    count = 2*n + diagonal
                    if count == 0:
                        continue
                    successor = list(lengths)
                    for i in selected:
                        successor[i] += 1
                    if diagonal:
                        successor.append(1)
                    state = tuple(successor)
                    loss = cost + 6*count + 7*(count % 2) - count*count
                    next_cost[state] = min(next_cost.get(state, loss), loss)
    state_cost = next_cost
    result.append({'sums': level+1, 'states': len(state_cost), 'minimum_loss': min(state_cost.values())})
assert [r['minimum_loss'] for r in result] == [12,20,28,36,44,52,56]
print(json.dumps(result))
