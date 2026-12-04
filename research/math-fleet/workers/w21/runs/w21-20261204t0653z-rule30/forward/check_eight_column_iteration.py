"""Exact Boolean checks on a proposed period-two gate renormalization; no root inference."""
import json

def cell(a, b, c):
    return a ^ (b | c)

def inverse_west(gates, depth, span):
    T = span + depth + 4
    east = gates(T)
    prev = [t & 1 for t in range(T)]
    cur = [1 if t & 1 else 1 ^ east[t // 2] for t in range(T)]
    cols = [prev, cur]
    for _ in range(2, depth+1):
        nxt = [cur[t+1] ^ (cur[t] | prev[t]) for t in range(len(cur)-1)]
        cols.append(nxt)
        prev, cur = cur, nxt
    return cols

def gap_word(gaps):
    p = sum(gaps)
    ones = {sum(gaps[:i]) for i in range(len(gaps))}
    return lambda T: [int(r%p in ones) for r in range(T//2+1)]

def driven(T):
    e = 58
    G = []
    for _ in range(T//2+1):
        G.append(e & 1)
        for b in (0, 1):
            e = ((e<<1) | b) ^ (e | (e>>1))
    return G

def run():
    # An entire doubly periodic, unforced spacetime, not merely a symbolic gate.
    # Move west one column by the inverse recurrence on time words.
    width, period = 155, 10
    temporal = gap_word([5])
    tor = inverse_west(temporal,width+2,2*period)
    columns = [[tor[m][t] for t in range(period)] for m in range(width+2)]
    assert columns[width:width+2] == columns[:2]
    for m in range(width):
        for t in range(period):
            assert columns[m][(t+1)%period] == cell(columns[(m+1)%width][t],
                columns[m][t],columns[(m-1)%width][t])
    assert all(columns[width-1][2*r]==int(r==0) for r in range(5))
    assert columns[17][0] == columns[18][0] == 0
    example = gap_word([5,3,3,3,5])
    synt = inverse_west(example, 325, 0)
    assert all(synt[m][0]==0 for m in range(308,324))
    assert synt[307][0] == synt[324][0] == 1
    T = 180
    west = inverse_west(driven,T,T)
    black = {-m for m in range(1,T+1) if west[m][0]}
    black |= {i+1 for i in range(6) if (58>>i)&1}
    initial = sorted(black)
    G=[]
    interior=[]
    for t in range(T+1):
        assert (0 in black)==bool(t&1)
        if not t&1: G.append(int(1 in black))
        if t == 28:
            assert all(-m not in black for m in range(124,139))
            interior=[int(-m in black) for m in range(122,142)]
            assert interior==[west[m][t] for m in range(122,142)]
        if t != T:
            black={i for i in range(min(black)-1,max(black)+2)
                   if cell(i-1 in black, i in black, i+1 in black)}
    assert G==driven(T)[:len(G)]
    ones=[i for i,g in enumerate(G) if g]
    gaps=sorted(set(b-a for a,b in zip(ones,ones[1:])))
    assert gaps==[3,5]
    return dict(torus_space_time_periods=[width,period],torus_gate="10000",
                torus_even_zero_pair=[17,18],checked_torus_updates=width*period,
                symbolic_gate_gaps=[5,3,3,3,5],symbolic_maximal_even_zero_run=[308,323],
                east_seed_bits_at_1_through_6="010111",east_packed=58,
                finite_full_row_initial_black_positions=initial,
                finite_center_ages_checked=[0,T],finite_center_equals_age_mod_2=True,
                counterexample_age=28,western_zero_depths_inclusive=[124,138],
                neighboring_west_depths_122_through_141=interior,
                observed_even_gate_word=''.join(map(str,G)),observed_inter_one_gaps=gaps,
                full_target_proved=False)
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
