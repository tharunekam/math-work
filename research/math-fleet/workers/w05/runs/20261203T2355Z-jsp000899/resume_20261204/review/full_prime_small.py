"""Apply the published finite reduction to the three remaining small primes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'global_forcing'))
from verify_full_prime_polygons import verify

if __name__ == '__main__':
    for row in [(3,10009,8964,7),(5,10061,3834,2),(7,10039,5580,3)]:
        verify(*row)
