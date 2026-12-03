"""Replay the finite rank-six stages with independent difference and bin algorithms."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import combinations
from math import ceil
from pathlib import Path
import json
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DEPARTURE = HERE.parent / 'resume-departure'
AUDIT = HERE.parent / 'audit'
if not AUDIT.is_dir():
    AUDIT = HERE.parent.parent / 'publication-audit'


def room_table(file):
    return {int(k):Fraction(v) for k,v in json.loads(file.read_text())['room'].items()}


def main():
    if not __debug__:
        raise RuntimeError('The finite replay requires Python assertions.')
    old = {
        3: {j:Fraction(v,1000) for j,v in enumerate([483,342,252,200,166,149,141,129,122,119,117,116],7)},
        4: room_table(AUDIT/'height4-tight-room.json'),
        5: room_table(DEPARTURE/'height5_corridor.json'),
    }
    obj = json.loads((HERE/'height6_low_rows.json').read_text())
    rows = obj['rows']
    assert [r[0] for r in rows] == list(range(15,27))
    next_room = Fraction(obj['join_27'])
    assert next_room == Fraction(757,1000)
    def bill(k,j):
        costs = [tbl[min(j,max(tbl))] for a,tbl in old.items() if a>=k and j>=min(tbl)]
        return min(costs, default=Fraction(10))
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'separations'
        subprocess.run(['g++','-O3','-std=c++20',str(HERE/'verify_height6_separations.cpp'),'-o',str(exe)],check=True)
        for s, width, d, shift, bits, milli, expected in reversed(rows):
            B = 1 << s
            reserve = Fraction(milli,1000)
            limits = []
            for k in range(1,6):
                for i in range(bits):
                    j=s-i
                    if k<=2: limits.append(B)
                    elif j<k: limits.append(-1)
                    else: limits.append(ceil(B*(reserve-bill(k,j)))-1)
            payload=' '.join(map(str,[bits,d,*limits]))
            output=subprocess.run([exe],input=payload,text=True,capture_output=True,check=True).stdout
            assert output==f'Verified all {d-1} positive differences\n'
            low=[1<<i for i in range(s)]
            residuals=sorted(b*B+sum(terms) for b in range(3) for k in range(6-b) for terms in combinations(low,k))
            # Evaluate each active bin at its leftmost integer and at every
            # entry event -e in it. These give its exact maximum weight.
            def weight(c):
                return bisect_right(residuals,width-1-c)-bisect_left(residuals,-c)
            maxima={}
            for e in residuals:
                blk=(shift-e)//d
                maxima[blk]=max(maxima.get(blk,0),weight(-e))
            # Merge the touched ranges before summing to avoid enumerating
            # any gap between far residual patterns.
            ranges=[]
            for e in reversed(residuals):
                lo=(shift-e)//d
                hi=(shift+width-1-e)//d
                if ranges and lo<=ranges[-1][1]+1:
                    ranges[-1][1]=max(ranges[-1][1],hi)
                else:ranges.append([lo,hi])
            upper=sum(max(maxima.get(blk,0),weight(blk*d-shift)) for lo,hi in ranges for blk in range(lo,hi+1))
            assert upper==expected<width,(s,upper,expected,width)
            term=max(old[5][s],old[4][s-1],old[3][min(18,s-2)])
            current=Fraction(width+30,B)+max(reserve,next_room,term)
            assert str(current)==obj['room'][str(s)]
            next_room=current
            print(f's={s} gaps={d-1} coverage={upper} width={width} room={current}',flush=True)
    assert Fraction(obj['room']['17'])<1

if __name__=='__main__':main()
