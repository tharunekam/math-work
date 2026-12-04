"""Independent coordinate-based Savage Go verifier for explicit histories and small boards."""
from collections import deque
from itertools import combinations
import json
import sys


class Board:
    def __init__(self, width, height):
        self.points = frozenset((x, y) for y in range(height) for x in range(width))
        self.width = width
        self.neighbors = {
            p: self.points & {(p[0]+1,p[1]), (p[0]-1,p[1]), (p[0],p[1]+1), (p[0],p[1]-1)}
            for p in self.points
        }
        self.start = (frozenset(), frozenset(), True, 1)

    def bounded(self, stones, empty):
        seen = set()
        dead = set()
        for p in stones:
            if p in seen:
                continue
            group = {p}
            stack = [p]
            has_liberty = False
            while stack:
                a = stack.pop()
                for b in self.neighbors[a]:
                    if b in empty:
                        has_liberty = True
                    elif b in stones and b not in group:
                        group.add(b)
                        stack.append(b)
            seen.update(group)
            if not has_liberty:
                dead.update(group)
        return frozenset(dead)

    def choices(self, state, size):
        black, white, black_turn, _ = state
        own, enemy = (black, white) if black_turn else (white, black)
        free = self.points - black - white
        for places in combinations(sorted(free), size):
            m = frozenset(places)
            holes = free - m
            cap = self.bounded(enemy, holes)
            if self.bounded(own | m, holes | cap):
                continue
            placed = own | m
            rest = enemy - cap
            next_state = (placed,rest,False,len(cap)+1) if black_turn else (rest,placed,True,len(cap)+1)
            yield m, cap, next_state, bool(cap and not rest)

    def moves(self, state):
        empty = self.points - state[0] - state[1]
        for sz in range(min(len(empty),state[3]), -1, -1):
            choices = list(self.choices(state, sz))
            if choices:
                return choices
        raise ValueError("No legal placement in a reachable position")

    def mask(self, points):
        return sum(1 << (x+self.width*y) for x,y in points)

    def replay(self, path):
        state = self.start
        for mask in path:
            [(m, cap, state, terminal)] = [edge for edge in self.moves(state) if self.mask(edge[0]) == mask]
            if terminal:
                raise ValueError("History continues after annihilation")
        empty = self.points - state[0] - state[1]
        return {
            "black": self.mask(state[0]), "white": self.mask(state[1]),
            "black_to_play": state[2], "allowance": state[3],
            "free": self.mask(empty),
            "legal_cardinalities_without_allowance": [
                k for k in range(len(empty)+1) if list(self.choices(state,k))
            ],
            "maximal_moves": [self.mask(e[0]) for e in self.moves(state)],
        }

    def exhaust(self):
        queue = deque([self.start])
        incoming = {self.start: 0}
        edges = {}
        while queue:
            s = queue.popleft()
            edges[s] = []
            for _, _, t, terminal in self.moves(s):
                if terminal:
                    continue
                if t not in incoming:
                    incoming[t] = 0
                    queue.append(t)
                incoming[t] += 1
                edges[s].append(t)
        queue = deque(s for s in incoming if incoming[s] == 0)
        sorted_count = 0
        while queue:
            s = queue.popleft()
            sorted_count += 1
            for t in edges[s]:
                incoming[t] -= 1
                if incoming[t] == 0:
                    queue.append(t)
        return {"absolute_states":len(edges), "nonterminal_edges":sum(map(len,edges.values())),
                "topologically_sorted_states":sorted_count, "acyclic":sorted_count==len(edges)}


if __name__ == "__main__":
    board = Board(int(sys.argv[1]), int(sys.argv[2]))
    result = board.replay([int(s) for s in sys.argv[3:]]) if len(sys.argv)>3 else board.exhaust()
    print(json.dumps(result, indent=2))
