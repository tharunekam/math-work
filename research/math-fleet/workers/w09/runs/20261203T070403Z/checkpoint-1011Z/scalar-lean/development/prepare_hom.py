from pathlib import Path
import time
b=Path(__file__).resolve().parent
(b/'HomBody.lean').write_text('\n'.join('' if s.startswith('import ') else s for s in (b/'HomogeneousFaces.lean').read_text().splitlines())+'\n')
(b/'hom-dev.version').write_text(str(time.time_ns()))
