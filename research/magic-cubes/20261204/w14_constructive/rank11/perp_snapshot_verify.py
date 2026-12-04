"""Check each point in the frozen prefix of the auxiliary isogeny scans."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import perp_point_verify as v
h=Path(__file__).resolve().parent
with TemporaryDirectory() as d:
 dest=Path(d);(dest/'perp_rational.log').symlink_to(h/'perp_rational.log');(dest/'perp_eisenstein.log').symlink_to(h/'perp_eisenstein16.log');v.here=dest;v.run(sys.argv[1])
