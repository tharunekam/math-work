"""Numerical diagnostic only: continuum weighted R4 envelope on beta densities."""
import json
import numpy as np
from scipy.special import betainc
from scipy.signal import fftconvolve
from scipy.optimize import minimize_scalar
n=8192
edges=np.linspace(0.,1.,n+1)
lags=np.arange(2*n-1)/n
def values(alpha):
    w=np.diff(betainc(alpha,alpha,edges))
    q=fftconvolve(w,w)
    nu=fftconvolve(q,q[::-1])[len(q)-1:]
    nu=np.maximum(n*nu,0)
    envelope=(2+lags)*nu/4
    j=int(np.argmax(envelope))
    return {"alpha":float(alpha),"energy":float(nu[0]),
        "envelope_sup":float(envelope[j]),
        "max_lag":float(lags[j]),
        "candidate_cubed_cap":float(1/envelope[j])}
result=minimize_scalar(lambda a:values(a)["envelope_sup"],bounds=(.4,1.2),
    method="bounded",options={"xatol":1e-8})
print(json.dumps({"scope":"floating_point_diagnostic_no_certificate",
    "bins":n,"restricted_family":"symmetric beta(alpha,alpha)",
    "rows":[values(a) for a in [.45,.5,.55,.6,.65,.75,1.]],
    "restricted_optimizer":values(result.x),
    "limitation":"Restricted ansatz, discretization and floating point; no general inequality or new asymptotic bound established."},indent=2))
