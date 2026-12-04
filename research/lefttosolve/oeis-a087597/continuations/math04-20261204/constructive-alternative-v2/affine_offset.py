"""Generate every possible n of a specified decimal length for D(T_(5n))=T_n."""
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


def triangular(n):
    return n*(n+1)//2


def difference(n):
    digits=str(n)
    return int(''.join(str(abs(int(a)-int(b))) for a,b in zip(digits,digits[1:])) or '0')


def next_state(state):
    digit,carry=state
    quotient,remainder=divmod(carry-digit,5)
    assert remainder==0
    residue=(3*quotient)%5
    higher=residue if residue%2==carry%2 else residue+5
    value=carry+25*abs(digit-higher)-digit
    assert value%10==0
    return higher,value//10


def states():
    return [(digit,carry) for carry in range(-1,25) for digit in range(10) if (carry-digit)%5==0]


def cycle_data():
    cycles=set()
    at_acceptance=set()
    maximum_preperiod=0
    for start in states():
        trail=[]
        positions={}
        state=start
        while state not in positions:
            positions[state]=len(trail)
            trail.append(state)
            state=next_state(state)
        first=positions[state]
        maximum_preperiod=max(maximum_preperiod,first)
        cycle=trail[first:]
        rotations=[tuple(cycle[i:]+cycle[:i]) for i in range(len(cycle))]
        cycles.add(min(rotations))
        for i,(digit,carry) in enumerate(cycle):
            if digit==0 or digit!=carry:
                continue
            word=''.join(str(cycle[(i-j)%len(cycle)][0]) for j in range(len(cycle)))
            at_acceptance.add(Fraction(int(word),10**len(word)-1))
    return cycles,maximum_preperiod,at_acceptance


def last_index(upper):
    if upper < 0:
        return -1
    return (isqrt(8*upper+1)-1)//10


def possible_indices(length):
    assert length>0
    cut=(length+1)//2+1
    high_length=length-cut
    if high_length<=0:
        return set(range(last_index(10**(length-1)-1)+1,last_index(10**length-1)+1))
    high_words=set()
    for state in states():
        digits=[state[0]]
        for j in range(1,high_length):
            state=next_state(state)
            digits.append(state[0])
        if state[0]!=0 and state[0]==state[1]:
            high_words.add(int(''.join(map(str,reversed(digits)))))
    scale=10**cut
    result=set()
    for high in high_words:
        low=high*scale
        stop=(high+1)*scale
        first=last_index(low-1)+1
        last=last_index(stop-1)
        assert last-first+1<=15
        result.update(range(first,last+1))
    assert len(result)<=780
    return result


def run():
    cycles,preperiod,mantissas=cycle_data()
    assert preperiod==13 and mantissas=={Fraction(1775,3333),Fraction(1085,3333),Fraction(590,909)}
    exact=[]
    # Complete small index enumeration validates both the high interval and its boundary rounding.
    small_limit=last_index(10**7-1)
    brute={n for n in range(1,small_limit+1) if difference(triangular(5*n))==triangular(n)}
    generated=set()
    for length in range(1,8):
        generated.update(n for n in possible_indices(length) if difference(triangular(5*n))==triangular(n))
    assert brute==generated=={6}
    # Reach past the longest preperiod in each parity and one full period of the high word.
    for length in [32,33,34,35,36,37,38,39]:
        possibilities=possible_indices(length)
        matches=[n for n in sorted(possibilities) if difference(triangular(5*n))==triangular(n)]
        exact.append({'length':length,'candidate_count':len(possibilities),'positive_matches':matches})
    return {'equation':'D(T_(5n)) = T_n','scope':'all nonnegative n at each requested length; n=0 recorded separately',
            'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
            'high_start_states':len(states()),'maximum_preperiod':preperiod,
            'cycles':[list(c) for c in sorted(cycles)],
            'accepting_mantissas':[str(x) for x in sorted(mantissas)],'candidate_bound_per_length':780,
            'brute_index_range_inclusive':[1,small_limit],'small_positive_matches':sorted(brute),
            'zero_index_is_trivial_solution':True,'full_period_of_each_length_parity':exact,
            'unbounded_solution_established':False}


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
