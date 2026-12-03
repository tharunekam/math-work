#!/usr/bin/env bash
set -eu
if test -f /workspace/scratch/05e0b90a0d8e/a113917/implementation/local-imports-started; then
  echo "Shared isolated canonical compile selected. No global staging performed."
  exit 65
fi
source /workspace/scratch/993f2fea07fd/lean-env/env.sh
src=/workspace/scratch/05e0b90a0d8e/a242802/resume-1314/scout-followup
python - "$src" "$OMA_FC" <<'PY'
import sys,hashlib
from pathlib import Path
src,fc=map(Path,sys.argv[1:]);pairs=[('113917-statement.lean','OMAStatements/S_oeis_a113917.lean','33dfcdae0bce3d7980df35f77f62d0231f50fbfe'),('113917-reduction.lean','OMAReductions/R_oeis_a113917_R1.lean','dce800d3311076be037c9b04550858ea1cca39bd'),('113917-verifier.lean','OMAReductions/R_oeis_a113917_R1_H2_R1.lean','41a2c584e61ec3d87ca2e96477f653449429fa0f')]
for name,dest,sha in pairs:
 data=(src/name).read_bytes();assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha
 path=fc/dest
 if path.exists():assert path.read_bytes()==data,path
 else:path.write_bytes(data)
PY
cd "$OMA_FC"
exec lake build OMAReductions.R_oeis_a113917_R1_H2_R1
