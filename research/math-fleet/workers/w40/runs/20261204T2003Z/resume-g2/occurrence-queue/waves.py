from pathlib import Path
import sys
d=Path(__file__).resolve().parent;w=Path(sys.argv[1]);s=(d/'DenseTree.lean').read_text();p=s.index('structure State');s=s[:p]+(d/'Waves.lean.in').read_text()+'\nend W40DenseTree\n#print axioms W40DenseTree.impossible\n';(w/'WaveTree.lean').write_text(s.replace('W40DenseTree','W40WaveTree'))
