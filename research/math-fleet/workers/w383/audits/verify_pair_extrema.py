"""Exhaustively verify the 2-column Rule 30 extremal graph and two exact tori."""

POTENTIAL = [1,1,5,5,0,0,9,9,2,2,9,9,4,4,8,8,3,3,9,9,4,4,9,9,4,4,7,7,0,0,6,6,1,1,5,5,0,0,9,9,2,2,9,9,4,4,6,6,3,3,5,5,0,0,9,9,4,4,7,7,4,4,6,6]
RANK = [3,2,2,3,4,4,3,3,3,2,0,0,5,5,3,2,3,2,0,0,5,5,0,0,1,1,3,2,7,7,3,2,5,5,3,3,4,4,3,2,3,3,0,0,5,5,4,4,3,2,6,6,4,4,4,4,3,2,3,2,5,5,3,2]
PHASE = {49: 0, 27: 1, 9: 2, 31: 3, 63: 3, 1: 4, 2: 5, 39: 6, 57: 7, 15: 8, 17: 0, 59: 1}
LABELS = [1,3,1,3,1,2,3,1,3]
TRANSFER = [1,1,1,1,0,0,5,5,2,2,5,5,0,0,4,4,3,3,5,5,0,0,5,5,4,4,3,3,0,0,2,2,1,1,1,1,0,0,5,5,2,2,5,5,0,0,2,2,3,3,1,1,0,0,5,5,4,4,3,3,0,0,2,2]
PERIOD_FIFTEEN = [23100, 19271, 31080, 3885, 20965]

def successors(s, width):
    mask = 2**width - 1
    h = 2**(width-1)
    for left in [0, 1]:
        for right in [0, 1]:
            yield (((s << 1) | left) ^ (s | ((s >> 1) | (right*h)))) & mask

def ring_step(x, width):
    mask = 2**width - 1
    left = ((x << 1) | (x >> (width-1))) & mask
    right = (x >> 1) | ((x & 1) << (width-1))
    return left ^ (x | right)

def previous_col(pair, p):
    b, c = pair
    return ((b >> 1) | ((b & 1) << (p-1))) ^ (b | c), b

def orbit(pair, p):
    visited = {}
    while pair not in visited:
        visited[pair] = len(visited)
        pair = previous_col(pair, p)
    return visited, visited[pair], len(visited) - visited[pair]

def check():
    assert max(POTENTIAL) == 9 and max(RANK) == 7 and max(TRANSFER) == 5
    edges = tight = core = 0
    graph = {s: set() for s in PHASE}
    for s in range(64):
        white_left = 1-(s&1)
        black_right = (s>>1)&1
        if s in PHASE:
            assert s&3 == LABELS[PHASE[s]]
        for v in set(successors(s, 6)):
            edges += 1
            delta = POTENTIAL[s] + 9*(white_left+1-black_right) - 5 - POTENTIAL[v]
            assert delta >= 0
            assert TRANSFER[v] + black_right <= TRANSFER[s] + 5*white_left
            good = delta == 0 and s in PHASE and v in PHASE
            if good:
                assert PHASE[v] == (PHASE[s]+1)%9
                core += 1
                graph[s].add(v)
            if delta == 0: tight += 1
            assert int(not good) <= 8*delta + RANK[v]-RANK[s]
    for start in graph:
        reached = {start}
        for _ in graph:
            reached |= {v for u in reached for v in graph[u]}
        assert reached == set(graph)
    # The nine-phase pair is transient under the spatial reconstruction.
    b,c = [sum(((label>>j)&1)<<t for t,label in enumerate(LABELS)) for j in (0,1)]
    trajectory, mu, period = orbit((b,c), 9)
    assert (b,c,mu,period) == (479,362,12,135)
    # Spacetime on the 155-ring attains both transfer constants.
    ring, mu, period = orbit((1015,341),10)
    assert (mu,period) == (0,155)
    right_to_left = [pair[1] for pair in ring]
    words = [right_to_left[-i%155] for i in range(155)]
    rows = [sum(((word>>t)&1)<<i for i,word in enumerate(words)) for t in range(10)]
    assert all(ring_step(row,155)==rows[(t+1)%10] for t,row in enumerate(rows))
    left = [1-((row>>154)&1) for row in rows]
    right = [row&1 for row in rows]
    assert sum(left)==1 and sum(right)==5
    assert sum(left[t%10] for t in range(4,13))==0
    assert sum(right[t%10] for t in range(4,13))==5
    assert all(ring_step(row,15)==PERIOD_FIFTEEN[(t+1)%5] for t,row in enumerate(PERIOD_FIFTEEN))
    pair_whites=[2-((row>>14)&1)-(row&1) for row in PERIOD_FIFTEEN]
    assert pair_whites==[1,0,1,1,0]
    print(dict(states=64, distinct_edges=edges, tight_edges=tight, core_edges=core,
               core_states=len(PHASE), max_rank=7, extremal_left_preperiod=12,
               extremal_left_period=135, C2_upper='3/10', transfer_factor=5, transfer_offset=5))

if __name__ == '__main__':
    check()
