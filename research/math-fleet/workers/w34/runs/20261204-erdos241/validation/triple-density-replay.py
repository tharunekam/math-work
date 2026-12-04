import json
import numpy as np
from scipy.special import betainc
from scipy.signal import fftconvolve
from scipy.optimize import minimize_scalar
n=8192
edges=np.linspace(0,1,n+1)
def stats(a):
 w=np.diff(betainc(a,a,edges))
 q=fftconvolve(w,w)
 triple=n*fftconvolve(q,w)
 j=int(np.argmax(triple))
 return {"alpha":float(a),"sup_triple":float(triple[j]),"peak_x":float((j+1.5)/n),"cap_cubed":float(2/triple[j])}
z=minimize_scalar(lambda a:stats(a)["sup_triple"],bounds=(.3,1),method="bounded",options={"xatol":1e-8})
print(json.dumps({"scope":"unproved floating-point restricted ansatz", "bins":n,
"rows":[stats(a) for a in [.3,.4,.45,.5,.55,.6,.7,1]],
"optimizer":stats(z.x)},indent=2))
