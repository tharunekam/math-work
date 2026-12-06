from rank15 import *
import exact_pair_verify as E
for (S,m),cap in E.R.items():
 v=list(R[S]);i=m==3;assert cap<v[i];v[i]=cap;R[S]=tuple(v)
