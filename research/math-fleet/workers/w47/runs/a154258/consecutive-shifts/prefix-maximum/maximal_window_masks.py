"""Return all inclusion-maximal masks of admissible Fibonacci shifts for any exact window length."""
from argparse import ArgumentParser


def maximal_masks(width, parity):
    if width < 1 or parity not in (0,1):
        raise ValueError("positive integral width and parity 0 or 1 required")
    f=[0,1]
    while f[-1] <= width:
        f.append(f[-2]+f[-1])
    k=max(6,len(f)-1+3)
    while len(f)<=2*k:
        f.append(f[-2]+f[-1])
    assert width < f[k-3]
    rectangle={f[i]+f[j]**2 for i in range(2,2*k+1) for j in range(2,k+1) if i%3 or j%3}
    windows={}
    for x in rectangle:
        for j in range((x-parity)%2,width,2):
            anchor=x-j
            windows[anchor]=windows.get(anchor,0) | (1<<j)
    maximal=[]
    for mask in sorted(set(windows.values()),key=lambda m:(-m.bit_count(),m)):
        if all(mask & a != mask for a in maximal):
            maximal.append(mask)
    return k,len(rectangle),maximal


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("width",type=int); ap.add_argument("parity",type=int,choices=(0,1))
    args=ap.parse_args()
    k,n,masks=maximal_masks(args.width,args.parity)
    import json
    print(json.dumps({"width":args.width,"parity":args.parity,"K":k,"rectangle_size":n,
                      "maximal_count":len(masks),"masks":[hex(x) for x in masks]}))
