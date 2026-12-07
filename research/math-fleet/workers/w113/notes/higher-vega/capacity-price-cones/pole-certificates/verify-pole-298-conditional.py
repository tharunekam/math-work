"""Check a correlated mixture against every original new-old and new-new coefficient."""
from fractions import Fraction
from pathlib import Path
import json
import sys
import numpy as np


def read(path):
    return json.loads(path.read_bytes())


def check(source, prior_path, packet_path):
    source_data = read(source / "original.json")
    weights = np.array(source_data["V"], dtype=np.int64)
    graph = np.array([[mask >> j & 1 for j in range(16)]
                      for mask in source_data["G"]], dtype=np.int64)
    mass = weights.sum(1)
    perm = [5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15]
    by_vector = {tuple(w): i for i, w in enumerate(weights)}
    reflect = np.array([by_vector[tuple(w[perm])] for w in weights])
    assert np.array_equal(graph, graph[np.ix_(perm, perm)])
    assert np.array_equal(reflect[reflect], np.arange(len(weights)))
    base = read(prior_path)
    certificate = read(packet_path)
    assert certificate["prerequisite"] == prior_path.name
    omitted = set(base["omitted"])
    kept = sorted(set(range(len(weights))) - omitted)
    assert len(kept) == 13724
    tickets = np.array([z[1] for z in source_data["mixture"]] * 2)
    denominator = int(tickets.sum())
    primary = np.memmap(source / "rows.u16", dtype="<u2", mode="r",
                        shape=(len(weights), len(tickets)//2, 16))
    old = np.concatenate((primary[kept], primary[reflect[kept]][:,:,perm]), axis=1)
    assert np.all(old.sum(2) == mass[kept,None])
    assert np.all(old <= 2 * weights[kept,None,:])
    old_neighbors = (old @ graph).astype(np.int16)

    items = certificate["cases"]
    indices = [r["ray"] for r in items]
    assert len(set(indices)) == len(indices) and set(indices) <= omitted
    scales = np.array([r["scale"] for r in items], dtype=np.int64)
    den = np.array([r["d"] for r in items], dtype=np.int64)
    assert min(scales) > 0 and min(den) > 0
    means = np.zeros((len(indices), len(tickets), 16), dtype=np.int64)
    diagonals = []
    old_min = None
    for k, item in enumerate(items):
        i = item["ray"]
        freq = np.zeros(len(tickets), dtype=np.int64)
        diag = 4 * int(mass[i])**2 * denominator * int(den[k])
        for t, p, z0 in item["conditional"]:
            z = np.array(z0, dtype=np.int64)
            assert 0 <= t < len(tickets) and p > 0
            assert z.shape == (16,) and np.all(z >= 0) and np.all(z <= 2 * weights[i])
            assert z.sum() == mass[i]
            freq[t] += p
            means[k,t] += p*z
            diag -= 25 * int(tickets[t]) * p * int(z @ graph @ z)
        assert np.all(freq == den[k]) and diag > 0
        weighted = means[k] * tickets[:,None]
        assert 29 * int(mass.max())**2 * denominator * int(den[k]) < 2**62
        mixed = (4*mass[kept]*mass[i]*denominator*den[k] -
                 25*np.einsum('sti,ti->s', old_neighbors, weighted, dtype=np.int64))
        assert min(mixed) >= 0
        lo = Fraction(int(min(mixed)), denominator * int(den[k]))
        old_min = lo if old_min is None else min(old_min,lo)
        diagonals.append(diag*int(den[k]))

    combined = mass[indices]*den
    assert 29 * int(combined.max())**2 * denominator < 2**62
    a = means.reshape(len(items), -1)
    adjoint = ((means @ graph)*tickets[:,None]).reshape(len(items), -1)
    polar = 4*denominator*np.outer(combined,combined) - 25*a@adjoint.T
    np.fill_diagonal(polar, diagonals)
    assert np.array_equal(polar,polar.T)
    minorant = np.minimum(polar,0).astype(object)
    np.fill_diagonal(minorant,diagonals)
    surplus = minorant @ scales.astype(object)
    assert min(surplus) > 0
    costs = [Fraction(denominator*int(d)**2*int(mass[i])**2*int(c), int(s))
             for d,i,c,s in zip(den,indices,scales,surplus)]
    prior_gap = Fraction(238691,10**12)
    gap = 1/(1/prior_gap + 200*sum(sorted(costs,reverse=True)[:16]))
    rounded = Fraction(int(gap*10**12), 10**12)
    return dict(original=len(weights), prior=len(kept), additional=len(items),
                total=len(kept)+len(items), new_old=len(items)*len(kept),
                minimum_new_old_residue=str(old_min),
                new_new_including_diagonal=len(items)*(len(items)+1)//2,
                new_negative_unordered=int(np.count_nonzero(polar < 0))//2,
                positive_new_scaled_rows=len(items), strict_gap=str(rounded),
                normalized_upper=str(Fraction(1,50)-rounded))


if __name__ == '__main__':
    print(json.dumps(check(*map(Path,sys.argv[1:])), indent=2))
