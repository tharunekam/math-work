"""Sweep the original W02 eight-red shape independently of the different centered frontier-six exclusions."""
from intervals import run
shape = [96,83,64,0,25,38,39,4]
# One-based cells, with 250 representing the location of the smallest red.
seeds = [250 + k for k in shape]
# Each offset is the zero-based location of the smallest red in the board.
configs = [
    (256,79),(256,56),(256,33),(256,10),(256,0),(256,102),(256,125),(256,148),(256,159),
    (192,47),(192,0),(192,95),(208,56),(224,64),(240,72),(160,32),(144,24),
]
if __name__ == '__main__':
    run([(250-i,250-i+n-1) for n,i in configs],seeds=seeds,group='verified')
