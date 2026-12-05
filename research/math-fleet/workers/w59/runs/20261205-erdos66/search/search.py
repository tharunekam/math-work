"""Find finite ordered additive-representation certificates by dyadic extension."""
import argparse
import bisect
import fcntl
import json
import math
import os
from pathlib import Path
import random
import tempfile
import time

TARGET = "e66-log2-v1"


def interval(n):
    level = (n + 1).bit_length() - 1
    radius = 2 * (1 + math.isqrt(level - 1))
    return 2 * level - radius, 2 * level + radius


def verify(cert, *, dyadic=True):
    if type(cert) is not dict or cert.get("schema") != 1 or cert.get("target") != TARGET:
        raise ValueError("unrecognized certificate")
    H = cert.get("horizon")
    a = cert.get("elements")
    if type(H) is not int or H < 64 or (dyadic and H & (H - 1)):
        raise ValueError("invalid certificate horizon")
    if type(a) is not list or any(type(i) is not int or i < 0 or i >= H for i in a):
        raise ValueError("elements must be integers in [0,horizon)")
    if a != sorted(set(a)):
        raise ValueError("elements must be strictly increasing")
    counts = [0] * H
    for i, x in enumerate(a):
        for j in range(i, len(a)):
            s = x + a[j]
            if s >= H:
                break
            counts[s] += 1 if i == j else 2
    for n in range(64, H):
        lo, hi = interval(n)
        if not lo <= counts[n] <= hi:
            raise ValueError(f"row {n}: count {counts[n]} outside [{lo},{hi}]")
    return H, a


def certificate(H, points):
    return {"schema": 1, "target": TARGET, "horizon": H, "elements": points}


def read(path, *, dyadic=True):
    return verify(json.loads(path.read_text()), dyadic=dyadic)


def record(path, H, a, *, dyadic=True):
    cert = certificate(H, a)
    verify(cert, dyadic=dyadic)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_name(path.name + ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if path.exists() and read(path, dyadic=dyadic)[0] >= H:
            return
        tmp = None
        try:
            with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as f:
                tmp = Path(f.name)
                json.dump(cert, f, separators=(",", ":"))
                f.write("\n")
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp, path)
        finally:
            if tmp is not None:
                tmp.unlink(missing_ok=True)
    print(f"Verified every row 64..{H-1}; saved {len(a)} elements at {path}", flush=True)


def constraints(H, a):
    import numpy as np
    from scipy.sparse import coo_array

    old = np.array(a, dtype=int)
    base = np.zeros(H, dtype=int)
    # Each ordered pair whose two entries are already frozen contributes once.
    for x in old:
        rows = old[old >= H-x] + x-H
        base[rows] += 1
    bounds = np.array([interval(H+s) for s in range(H)])
    lower = (bounds[:, 0] - base + 1) // 2
    upper = (bounds[:, 1] - base) // 2
    # A[ s, j ] = 1 exactly when s-j is a frozen summand. Both orders contribute.
    cols = [np.arange(H-x, dtype=np.int32) for x in old]
    starts = np.concatenate(cols) if cols else np.empty(0, dtype=np.int32)
    ends = np.concatenate([c+x for c, x in zip(cols, old)]) if cols else starts.copy()
    A = coo_array((np.ones(len(starts)), (ends, starts)), shape=(H,H)).tocsc()
    return old, A, lower, upper


def local_search(H, old, A, lo, hi, rng, until):
    import numpy as np

    idx = np.arange(H) + H
    density = np.minimum(1., np.sqrt((2/(math.pi*math.log(2))) * np.log(idx+1)/(idx+1)))
    y = rng.random(H) < density
    vals = np.asarray(A @ y).astype(int)
    from scipy.fft import irfft, next_fast_len, rfft
    nfft = next_fast_len(2*H)
    frozen = np.zeros(H)
    frozen[old] = 1
    transform = rfft(frozen,nfft).conj()
    weights = np.ones(H)
    last = np.full(H, -100, dtype=int)
    best_loss = math.inf
    idle = 0
    for step in range(200*H):
        if time.monotonic() >= until:
            break
        violation = np.maximum(lo-vals,0) + np.maximum(vals-hi,0)
        bad = np.flatnonzero(violation)
        if not len(bad):
            return np.flatnonzero(y).tolist()
        loss = int(np.dot(violation,violation))
        if loss < best_loss:
            best_loss, idle = loss, 0
        idle += 1
        if idle >= 80:
            # Break ties at recurrent local optima in favor of the unsatisfied rows.
            weights *= .98
            weights[bad] += 1.
            idle = 0
        s = int(rng.choice(bad))
        up = vals[s] < lo[s]
        options = s - old[:np.searchsorted(old, s, side="right")]
        options = options[~y[options] if up else y[options]]
        if not len(options):
            return None
        if up:
            gradient = np.maximum(0,2*(vals-hi)+1) - np.maximum(0,2*(lo-vals)-1)
        else:
            gradient = np.maximum(0,2*(lo-vals)+1) - np.maximum(0,2*(vals-hi)-1)
        # Correlation computes the weighted cost of every possible single flip.
        # All feasibility and final acceptance decisions use exact integer counts.
        costs = irfft(rfft(gradient*weights,nfft)*transform,nfft)[options]
        costs += 3*(step-last[options] <= 7) + .6*rng.random(len(options))
        selected = options[np.argmin(costs)]
        rows = selected + old[:np.searchsorted(old,H-selected)]
        vals[rows] += 1 if up else -1
        y[selected] = up
        last[selected] = step
    return None


def extend(H, a, rng, until):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    old, A, lo, hi = constraints(H,a)
    if np.any(hi < 0) or np.any(lo > np.searchsorted(old, np.arange(H), side="right")):
        return None
    start = time.monotonic()
    y = local_search(H, old, A, lo, hi, rng, start + 0.65 * max(0., until-start))
    if y is None:
        seconds = until-time.monotonic()
        if seconds < .15:
            return None
        # Random priorities diversify feasible incumbents. Accept any verified incumbent,
        # including a feasible vector returned when HiGHS exhausts its time budget.
        costs = .8 + rng.normal(0, .8, size=H)
        res = milp(costs, integrality=np.ones(H, dtype=np.uint8), bounds=Bounds(0.,1.),
                   constraints=LinearConstraint(A,lo,hi),
                   options={"time_limit":seconds,"mip_rel_gap":1.,"node_limit":2000})
        if res.x is None:
            return None
        y = np.flatnonzero(res.x > .5).tolist()
    candidate = a + [H+j for j in y]
    try:
        verify(certificate(2*H, candidate))
    except ValueError:
        return None
    return candidate


def refit(H, a, rng, until):
    """Re-fit a diversified prefix and suffix together, preserving an initial segment."""
    import numpy as np
    from scipy.fft import irfft, next_fast_len, rfft

    N = 2*H
    fft_length = next_fast_len(2*N)
    freeze = int(rng.choice([0, 1, 2, 8, 16, 32]))
    y = np.zeros(N, dtype=bool)
    y[a] = True
    high = np.arange(H, N)
    y[H:] = rng.random(H) < np.sqrt(2*np.log(high+1)/(np.pi*np.log(2)*(high+1)))
    # Ordered pair counts, initialized exactly and updated exactly on each flip.
    vals = np.zeros(N, dtype=int)
    members = np.flatnonzero(y)
    for x in members:
        vals[x + members[members < N-x]] += 1
    lo = np.zeros(N, dtype=int)
    hi = np.full(N, N+1, dtype=int)
    lo[64:], hi[64:] = np.array([interval(n) for n in range(64,N)]).T
    weights = np.ones(N)
    last = np.full(N, -100)
    best_loss = math.inf
    idle = 0
    step = 0

    def energy(counts):
        return np.maximum(lo-counts, 0)**2 + np.maximum(counts-hi, 0)**2

    while time.monotonic() < until:
        error = energy(vals)
        bad = np.flatnonzero(error)
        if not len(bad):
            result = np.flatnonzero(y).tolist()
            verify(certificate(N, result))
            return result
        loss = int(np.sum(error[bad]))
        if loss < best_loss:
            best_loss, idle = loss, 0
        if idle > 130:
            weights *= .99
            weights[bad] += 2
            idle = 0
        idle += 1
        step += 1
        s = int(rng.choice(bad))
        up = vals[s] < lo[s]
        options = s-members[members <= s-freeze]
        options = options[~y[options] if up else y[options]]
        if up and s % 2 == 0 and s//2 >= freeze and not y[s//2]:
            options = np.append(options,s//2)
        if not len(options):
            return None
        move = 1 if up else -1
        grad = (energy(vals+2*move)-error)*weights
        costs = irfft(rfft(grad,fft_length)*rfft(y,fft_length).conj(),fft_length)[options]
        # Off-diagonal pairs contribute twice; the diagonal contributes once.
        diag = (energy(vals+1)-error)*weights if up else (energy(vals-1)-energy(vals-2))*weights
        inside = 2*options < N
        costs[inside] += diag[2*options[inside]]
        costs += 4*(step-last[options] < 8) + rng.random(len(options))
        selected = options[np.argmin(costs)]
        vals[selected+members[members < N-selected]] += 2*move
        if 2*selected < N:
            vals[2*selected] += 1
        y[selected] = up
        last[selected] = step
        members = np.flatnonzero(y)
    return None


def run(args):
    import numpy as np
    rng = np.random.default_rng(args.seed)
    choices = random.Random(args.seed)
    H0, points = read(args.resume)
    if args.output.exists():
        otherH, otherA = read(args.output)
        if otherH > H0:
            H0, points = otherH, otherA
    if args.max_horizon <= H0:
        print(f"Already verified through {H0-1}")
        return
    bestH, best = H0, points
    H, a = bestH, best
    attempts = failures = 0
    start = time.monotonic()
    deadline = start + args.seconds
    while time.monotonic() < deadline and 2*H <= args.max_horizon:
        attempts += 1
        attempt_end = min(deadline,time.monotonic()+args.attempt_seconds)
        do_refit = failures > 0 and attempts % 3 != 1
        if do_refit:
            H, a = bestH, best
            y = refit(H, a, rng, attempt_end)
        else:
            y = extend(H, a, rng, attempt_end)
        if y is not None:
            H, a = 2*H, y
            if H > bestH:
                record(args.output, H, a)
                bestH, best, failures = H, a, 0
            continue
        failures += 1
        # Re-fit the last dyadic block, occasionally two or three blocks. A new prefix
        # must pass every earlier row before it can lead to a longer certificate.
        levels = choices.choice((0,1,1,2,2,3)) if failures > 1 else 1
        H = max(64,bestH >> levels)
        a = best[:bisect.bisect_left(best,H)]
    print(f"Search finished after {attempts} extension attempts; best horizon {bestH}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--resume", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--seconds", type=float, default=180)
    parser.add_argument("--attempt-seconds", type=float, default=6)
    parser.add_argument("--max-horizon", type=int, default=4096)
    args = parser.parse_args()
    if args.verify:
        H, a = read(args.verify, dyadic=False)
        print(f"Verified every row 64..{H-1} with {len(a)} elements.")
    else:
        if (not args.resume or not args.output or
                not all(math.isfinite(t) and t > 0 for t in (args.seconds,args.attempt_seconds))):
            parser.error("search needs --resume, --output and positive time budgets")
        run(args)
