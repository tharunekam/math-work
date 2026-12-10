"""Instrument the fixed-excess audit with the stronger support-gap identity."""
import json
import numpy as np
try:
    import fixed_excess_completion_audit as baseline
except ModuleNotFoundError:
    import erdos552_fixed_excess_completion_audit as baseline

original_gap = baseline.gap
stats = dict(nonzero_controls=0, support_identity_checks=0, positive_defect_checks=0,
             two_neighbor_cancellation_checks=0, minimum_support_minus_degree=None,
             minimum_positive_mass_minus_degree=None)

def gap(B, counts):
    p = original_gap(B, counts)
    if not p:
        return p
    d = int(B[0].sum())
    E = B@B-(d-1)*np.eye(len(B),dtype=np.int64)-np.ones_like(B)
    S = np.any(E,axis=1)
    m = int(S.sum())
    r = B[:,S].sum(1)
    assert not np.any(r[~S]==1)
    slack = int(((r[S]-1)**2).sum()+(r[~S]*(r[~S]-2)).sum())
    assert slack==m*(m-d)
    assert p<=2*slack and d<m<=p
    for x in np.flatnonzero(~S & (r==2)):
        i,j = np.flatnonzero(B[x].astype(bool)&S)
        assert np.array_equal(E[i],-E[j]) and E[i,j]==0
        stats['two_neighbor_cancellation_checks']+=1
    bad = (S & (r>=2)) | (~S & (r>=3))
    assert p<=int((r[bad]*(r[bad]-1)).sum())<=2*slack
    stats['nonzero_controls']+=1
    stats['support_identity_checks']+=1
    stats['positive_defect_checks']+=1
    for key,val in [('minimum_support_minus_degree',m-d),('minimum_positive_mass_minus_degree',p-d)]:
        stats[key]=val if stats[key] is None else min(stats[key],val)
    return p

if __name__=='__main__':
    import contextlib, io
    baseline.gap=gap
    with contextlib.redirect_stdout(io.StringIO()):
        baseline.run()
    print(json.dumps(stats,indent=2,sort_keys=True))
