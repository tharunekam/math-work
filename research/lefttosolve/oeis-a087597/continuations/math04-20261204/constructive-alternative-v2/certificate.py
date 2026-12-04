"""Check the four decimal loops, their translation ideal, and exact sample words."""
from collections import Counter, deque
from hashlib import sha256
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import json

from word_candidates import candidates, difference, graph

LOW = '169540410522890836235784013'
HIGH = '56263274'
LOOPS = (
    '16451523054649784013',
    '562694405528034649784013',
    '1645152169540410522890836235784013',
    '16451521633989410522890836235784013',
)
H = int(HIGH[::-1])
T = 10**len(LOW)
LOW_VALUE = int(LOW[::-1])
BASE_M = H*T+LOW_VALUE
BASE_K = (8*BASE_M+1)//121


def path(start, text):
    a, c = start
    for digit in text:
        b = int(digit)
        new = c+121*abs(a-b)-9*a
        assert new%10 == 0
        a, c = b, new//10
    return a,c


def apply_word(indices):
    prefix = H
    for i in indices:
        u = LOOPS[i]
        prefix = 10**len(u)*prefix+int(u[::-1])
    m = T*prefix+LOW_VALUE
    k, rem = divmod(8*m+1,121)
    assert rem == 0 and 8*difference(m)+1 == 9*k
    assert k%8 == 1 and k%5 == 4
    return m,k


def parameters():
    ops = []
    for u in LOOPS:
        b = 10**len(u)
        c, rem = divmod((b-1)*H+int(u[::-1]),121)
        assert rem == 0
        ops.append((b,c))
    return ops


def modular_example(modulus, ops):
    assert gcd(modulus,10)==1
    todo = deque([0])
    prev = {0: None}
    while todo:
        z = todo.popleft()
        if (BASE_K+8*T*z-1)%modulus==0:
            break
        for i,(b,c) in enumerate(ops):
            w=(b*z+c)%modulus
            if w not in prev:
                prev[w] = z,i
                todo.append(w)
    else:
        raise AssertionError(modulus)
    indices=[]
    while prev[z] is not None:
        z,i=prev[z]
        indices.append(i)
    indices.reverse()
    m,k=apply_word(indices)
    assert k%modulus == 1%modulus
    return {'prime_to_ten_modulus':modulus,'high_to_low_loop_indices':indices,
            'decimal_digits':len(str(m)), 'K_mod_modulus':k%modulus}


def run():
    assert path((int(LOW[0]),14),LOW[1:]) == (3,25)
    for u in LOOPS:
        assert path((3,25),u)==(3,25)
    assert all(not v.startswith(u) for u in LOOPS for v in LOOPS if u!=v)
    assert path((3,25),HIGH)==(4,36)
    b0,c0=parameters()[0]
    ops=parameters()
    deltas=[(b-1)*c0-(b0-1)*c for b,c in ops[1:]]
    running=[];h=0
    for delta in deltas:
        h=gcd(h,delta);running.append(h)
    assert running[-2:]==[396,36] and BASE_K%36==1
    assert apply_word([])==(BASE_M,BASE_K)
    for length in range(1,5):
        ms=set()
        for indices in product(range(len(LOOPS)),repeat=length):
            m,k=apply_word(indices)
            assert m not in ms
            ms.add(m)
    initial,ends,edges=graph()
    residues=Counter();successes=[];example_count=0
    for m in candidates(110):
        k,r=divmod(8*m+1,121)
        assert r==0 and 8*difference(m)+1==9*k
        residues[k%5]+=1
        if isqrt(k)**2 == k:successes.append(m)
        example_count+=1
    assert (example_count,residues,successes)==(13554,{0:4792,1:2906,2:1,3:4508,4:1347},[])
    return {'linear_relation':'9m - 121D(m) = 14',
            'productive_carry_graph':{'vertices':len(edges),'edges':sum(map(len,edges.values())),
                                      'initial_states':len(initial),'accepting_states':len(ends)},
            'explicit_lsd_low':LOW,'explicit_lsd_loops':LOOPS,'explicit_lsd_high':HIGH,
            'base_m':BASE_M,'base_K':BASE_K,'base_K_mod_36':BASE_K%36,
            'affine_loop_translation_constants':[c for b,c in ops],
            'commutator_translations':deltas,'running_gcd':running,
            'explicit_words_checked_zero_through_four_loops':sum(4**j for j in range(5)),
            'modular_examples':[modular_example(m,ops) for m in [7,49,81,121,1001,9009,17017,171171]],
            'all_accepted_words_up_to_digits':110,'accepted_word_count':example_count,
            'K_residue_counts_modulo_five':dict(sorted(residues.items())),
            'global_squares_in_finite_check':successes,
            'unrestricted_integer_square_infinitude_proved':False,
            'source_sha256':{n:sha256(Path(__file__).with_name(n).read_bytes()).hexdigest()
                             for n in ['certificate.py','word_candidates.py']}}


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
