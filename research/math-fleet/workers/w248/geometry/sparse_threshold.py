"""Produce exact integral upper-norm sieve thresholds for the streamed tree."""
import sys
n,M=map(int,sys.argv[1:]);
def lower(e):
    a=(n*n-3)**2*10000**(2*e); b=13481**(2*e)
    return (a+b-1)//b
print(n,M,lower(M+1),*(lower(2*M-k+2) for k in range(M+1)))
