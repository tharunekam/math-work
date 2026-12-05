"""Grow a finite Erdős 66 witness by locally refitting overlapping intervals."""
import argparse
import math
from pathlib import Path
import time

import numpy as np
from scipy.fft import irfft, next_fast_len, rfft

from search import interval, read, record


def adjust(horizon, elements, target, rng, deadline, freeze_prefix=None):
    """Attempt a longer witness while allowing edits throughout most of its prefix."""
    size = 2*target
    fft_length = next_fast_len(3*target)
    inside = np.zeros(target, dtype=bool)
    inside[elements] = True
    tail = np.arange(horizon,target)
    inside[horizon:] = rng.random(len(tail)) < np.sqrt(2*np.log(tail+1)/(np.pi*np.log(2)*(tail+1)))
    members = np.flatnonzero(inside)
    counts = np.zeros(size, dtype=int)
    for x in members:
        counts[x+members] += 1
    lower = np.zeros(size, dtype=int)
    upper = np.full(size, size+1, dtype=int)
    lower[64:], upper[64:] = np.array([interval(n) for n in range(64,size)]).T
    freeze = int(rng.choice([16,20,24,32])) if freeze_prefix is None else freeze_prefix
    # Holding these low bits fixed gives a conservative allowance for future mixed pairs.
    lower[target:] -= 2*np.searchsorted(members[members<freeze], np.arange(target), side="right")
    weights = np.ones(size)
    weights[target:] = .18
    last = np.full(target,-100,dtype=int)
    best = math.inf
    idle = step = 0

    def penalty(values):
        return np.maximum(lower-values,0)**2 + np.maximum(values-upper,0)**2

    while time.monotonic() < deadline:
        error = penalty(counts)
        bad = np.flatnonzero(error)
        actual = bad[bad<target]
        if not len(actual):
            return members.tolist()
        loss = int(np.sum(error[actual]))
        if loss < best:
            best, idle = loss, 0
        if idle > 140:
            weights *= .997
            weights[actual] += 1
            weights[bad[bad>=target]] += .25
            idle = 0
        idle += 1
        step += 1
        n = int(rng.choice(bad if rng.random()<.06 else actual))
        up = counts[n] < lower[n]
        options = n-members
        options = options[(options>=freeze)&(options<target)]
        options = options[~inside[options] if up else inside[options]]
        if up and n%2 == 0 and freeze <= n//2 < target and not inside[n//2]:
            options = np.append(options,n//2)
        if not len(options):
            continue
        move = 1 if up else -1
        gradient = weights*(penalty(counts+2*move)-error)
        costs = irfft(rfft(gradient,fft_length)*rfft(inside,fft_length).conj(),fft_length)[options]
        diag = penalty(counts+1)-error if up else penalty(counts-1)-penalty(counts-2)
        costs += diag[2*options]*weights[2*options]
        costs += 3*(step-last[options]<8) + rng.random(len(options))
        change = options[np.argmin(costs)]
        counts[change+members] += 2*move
        counts[2*change] += 1
        inside[change] = up
        members = np.flatnonzero(inside)
        last[change] = step
    return None


def run(args):
    rng = np.random.default_rng(args.seed)
    horizon, points = read(args.resume,dyadic=False)
    if args.freeze_prefix is not None and not 0 <= args.freeze_prefix <= horizon:
        raise ValueError("fixed prefix length must lie within the input horizon")
    if args.output.exists():
        saved, saved_points = read(args.output,dyadic=False)
        if args.freeze_prefix is not None:
            bound=args.freeze_prefix
            if [x for x in saved_points if x<bound] != [x for x in points if x<bound]:
                raise ValueError("saved output has a different fixed prefix; use the file for this seed family")
        if saved > horizon:
            horizon, points = saved, saved_points
    stack = [(horizon,points)]
    best = horizon
    stride = 128
    failures = 0
    deadline = time.monotonic()+args.seconds
    while time.monotonic()<deadline and best<args.max_horizon:
        next_power = 1 << horizon.bit_length()
        target = min(args.max_horizon, next_power, horizon+stride)
        result = adjust(horizon,points,target,rng,min(deadline,time.monotonic()+args.attempt_seconds),args.freeze_prefix)
        if result is not None:
            horizon, points = target, result
            if horizon>best:
                record(args.output,horizon,points,dyadic=False)
                best=horizon
            stack.append((horizon,points))
            if len(stack)>32:
                stack.pop(0)
            stride=min(128,2*stride)
            failures=0
        else:
            stride=max(8,stride//2)
            failures+=1
            if failures>=3:
                if len(stack)>1 and rng.random()<.55:
                    stack.pop()
                horizon,points=stack[-1]
                failures=0
    print(f"Best certified horizon {best}.",flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--resume',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--seconds',type=float,default=180)
    p.add_argument('--attempt-seconds',type=float,default=4)
    p.add_argument('--max-horizon',type=int,default=8192)
    p.add_argument('--seed',type=int,default=65)
    p.add_argument('--freeze-prefix',type=int,help='preserve every membership bit below this index during refits')
    args=p.parse_args()
    if not all(math.isfinite(t) and t>0 for t in (args.seconds,args.attempt_seconds)):
        p.error('time budgets must be positive and finite')
    run(args)
