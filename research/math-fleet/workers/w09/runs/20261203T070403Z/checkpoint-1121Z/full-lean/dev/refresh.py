from pathlib import Path
import sys,time
base=Path(__file__).resolve().parent
modules=sys.argv[1:] or ['TopKernel','GroupAveraging','Elementary','TopLayers','GlobalIteration']
body='\n\n'.join('\n'.join('' if l.startswith('import ') else l for l in (base.parent/(n+'.lean')).read_text().splitlines()) for n in modules if (base.parent/(n+'.lean')).exists())
(base/'Input.lean').write_text(body+'\n')
(base/'version').write_text(str(time.time_ns()))
