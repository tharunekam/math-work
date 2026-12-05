from pathlib import Path
from hashlib import sha256
import argparse,json,shutil,sys
from array import array
q=Path(__file__).resolve().parent;sys.path.insert(0,str(q.parent/'native'))
from array_tables import convert
from whole import main as assemble
M='H1-f16'
w=int(sys.argv[1]);full=q/'whole'/(M+'-flat'+str(w));pruned=q/'whole'/(M+'-pruned'+str(w))
keys=['FlatLearned','FlatHints']
for nm in keys:
    base=full/(nm+'-original.lean')
    if not base.exists():shutil.copyfile(full/(nm+'.lean'),base)
    path=pruned/(nm+'.lean')
    src=(path if path.exists() else base).read_text()
    (full/(nm+'.lean')).write_text(src if path.exists() else convert(src))
assemble(w)
