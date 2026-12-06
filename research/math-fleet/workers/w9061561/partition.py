"""Partition every remaining 24-digit input index into disjoint closed intervals."""
import argparse
from scan import FIRST,STOP
N=32

def bounds(index):
    assert 0<=index<N
    length=STOP-FIRST+1
    return FIRST+index*length//N,FIRST+(index+1)*length//N-1

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('index',type=int);args=a.parse_args()
    intervals=[bounds(i) for i in range(N)]
    assert intervals[0][0]==FIRST and intervals[-1][1]==STOP
    assert all(x[1]+1==y[0] for x,y in zip(intervals,intervals[1:]))
    print(*bounds(args.index))
