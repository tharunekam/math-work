"""Replay the prescribed rank-23 frontier and the endpoint-groups kernel leaves."""
from check_quartic_closure import main

TARGETS = (
    'DepthNineteen6339Next',
    'DepthNineteen4539Upper',
    'CyclicAffineDefect',
    'ThreeLiteralIntervalBuffers',
    'PhysicalFourRank16Lattice',
    'PhysicalFourRank19Lattice',
    'PhysicalFourRank20Lattice',
    'Optimal16Rank23Minimax',
)

if __name__ == '__main__':
    main(TARGETS, 'endpoint-frontiers-hosted', 'endpoint and rank-23 frontier')
