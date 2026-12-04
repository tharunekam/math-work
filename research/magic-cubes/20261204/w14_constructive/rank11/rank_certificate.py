from data import *
import sys
sys.path.insert(0,str(here.parent.parent/'root'))
from fixed_ratio_selmer import certificate
print(certificate(d))
