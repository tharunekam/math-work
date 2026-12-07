import math,sys,json
from collections import defaultdict,Counter
from pathlib import Path
from functools import lru_cache
from sympy import factorint

def divisor_data(n):
 fs=factorint(n);ds=[1]
 for p,e in fs.items():ds=[j*int(p)**i for j in ds for i in range(e+1)]
 return ds
divisor_data=lru_cache(None)(divisor_data)
