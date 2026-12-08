"""Rebuild terminal reconstruction with the existing pinned compiler and kernel driver."""
import importlib.util
from pathlib import Path

DRIVER = Path(__file__).resolve().parents[1] / 'prime-path-kernel-replay.py'
spec = importlib.util.spec_from_file_location('prime_path_replay', DRIVER)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)

driver.DEPENDENCIES = (
    'UnarySupplierPath', 'BranchPathGain', 'BranchMultiplierInterval', 'BranchPathTail',
    'PrimePathBarrier', 'PrimePathEulerLoss', 'PrimePathFiniteEuler', 'PrimePathBound',
    'PrimePathCyclotomic', 'UnaryPathRecovery', 'PrimePathSingleTerminal',
    'PrimePathAllExponents', 'PrimePathFour', 'PrimePathTwo', 'PrimePathClassification',
)
driver.MODULES = (
    'PrimePathOddQuotient', 'PrimePathBinaryFactors', 'PrimePathTerminalBalance',
    'PrimePathWordUnique', 'PrimePathTerminalReconstruction', 'PrimePathCanonicalWord',
    'PrimePathCanonicalCriterion', 'PrimePathEvenEndpoint', 'PrimePathEvenClassification',
    'PrimePathEvenWords', 'PrimePathAllExponentUniqueness',
)

if __name__ == '__main__':
    driver.main()
