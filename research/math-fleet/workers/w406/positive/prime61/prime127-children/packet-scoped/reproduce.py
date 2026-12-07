"""Regenerate the four-state exact prime257 packet from pinned archived sources."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile

here=Path(__file__).resolve().parent
numeric,template,math_root=map(lambda x:Path(x).resolve(),sys.argv[1:])
data=template.read_bytes()
assert hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()=="7c14a9f737c75763a522b7e8aab5193c46940dcc"
with tempfile.TemporaryDirectory(prefix="w406-prime257-") as name:
    tmp=Path(name)
    subprocess.run(["node",str(here/"replay.cjs"),str(numeric),str(template),str(math_root),"-",str(tmp/"plan2.json"),"2"],check=True)
    subprocess.run([sys.executable,str(here/"merge_small.py"),str(tmp/"plan2.json"),str(tmp/"plan4.json"),"4"],check=True)
    subprocess.run([sys.executable,str(here/"render.py"),str(template),str(tmp/"plan4.json"),str(tmp/"Expected.lean")],check=True)
    source=tmp/"Expected.lean"
    assert hashlib.sha256(source.read_bytes()).hexdigest()=="bb6d885dad302bd9f9a37052890ddac57e10b13d0518caa80255be439ac8f50f"
    subprocess.run([sys.executable,str(here/"verify_encoding.py"),str(source),str(numeric/"47-degree-v2.lean"),str(tmp/"plan4.json")],check=True)
