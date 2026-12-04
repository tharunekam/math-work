"""Generate the 49-site specialization of the frozen geometric subset scanner."""
import sys
from pathlib import Path
source=Path(__file__).with_name('full_grid_check.cpp').read_text()
for a,b in [('constexpr int N=36;','constexpr int N=49;'),('using Key=array<long long,3>;','using Key=array<long long,4>;'),('c[4]{},hits=0;','c[5]{},hits=0;'),('<<" dfs_instances "','<<" rank_zero "<<c[4]<<" dfs_instances "')]:
    assert source.count(a)==1,a
    source=source.replace(a,b)
sys.stdout.write(source)
