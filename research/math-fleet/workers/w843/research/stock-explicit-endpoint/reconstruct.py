"""Recover the complete published analytic prefix, then discharge the exact R2.H1 endpoint."""
from pathlib import Path
import hashlib,json,sys

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def assemble(canonical, old):
    assert blob(canonical)=='1ed0f3d4a093f1457941130b286ca4496f2b0c12'
    assert blob(old)=='2b3d27ee11a84e0cf521d46402656a9ea2aa49ab'
    preamble, open_scope=old.split(b'open AnalyticOnNhd renaming',1)
    _,tail=old.split(b'namespace Fleet687.ExplicitSplit\n',1)
    body=canonical.split(b'open AnalyticOnNhd renaming',1)[1]
    stop='end Â\nend\nsection\nnamespace Ë\n'.encode()
    assert body.count(stop)==1
    body=body.partition(stop)[0]+'end Â\nend\n'.encode()
    old_end=b'  exact (norm_sub_le _ _).trans (by linarith [endpoint (x+h) (by linarith) (by linarith),\n    endpoint x le_rfl (by linarith)])'
    new_end='''  have upper : ‖E (x+h)‖ ≤ h/8 := endpoint (x+h) (by linarith) (by linarith)
  have lower : ‖E x‖ ≤ h/8 := endpoint x le_rfl (by linarith)
  exact (norm_sub_le _ _).trans (by linarith only [upper, lower])'''.encode()
    assert tail.count(old_end)==1
    return preamble+b'open AnalyticOnNhd renaming'+body+b'\nnamespace Fleet687.ExplicitSplit\n'+tail.replace(old_end,new_end)

if __name__=='__main__':
    source=assemble(Path(sys.argv[1]).read_bytes(),Path(sys.argv[2]).read_bytes())
    assert len(source)<512*1024
    Path(sys.argv[3]).write_bytes(source)
    print(json.dumps({'bytes':len(source),'git_blob':blob(source),'sha256':hashlib.sha256(source).hexdigest()}))
