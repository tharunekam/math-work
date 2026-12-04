from math import gcd
from functools import reduce
from pathlib import Path
import sys
sys.path.append(str(Path(__file__).resolve().parent.parent/'w14_fixed_columns'))
from columns import COLUMNS
for name,columns in COLUMNS.items():
    for j,c in enumerate(columns):
        # Use the given integer scale; the same representation is used for
        # the denominator theorem for t=15.
        A=max(c)
        bound=2**16 * 6*A**2 *(2*A*(A+1))**3
        print(name,j,'max input',A,'rank-at-most-two height cap in bits',bound.bit_length(),'exact cap',bound)
        if name=='t15':assert bound<2**267
