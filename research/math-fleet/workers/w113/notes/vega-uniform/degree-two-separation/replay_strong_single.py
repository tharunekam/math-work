from pathlib import Path
import base64,hashlib,json,lzma,subprocess,sys,tempfile

root=Path(__file__).resolve().parent
z=base64.b64decode((root/'chamber-single-strong.json.xz.b64').read_text().strip(),validate=True)
source=lzma.decompress(z)
assert hashlib.sha256(source).hexdigest()=='c91bd8d95b16b597931f299c4512a0bf901fb942e28a4245e5ce271d0bb96956'
with tempfile.TemporaryDirectory() as work:
    file=Path(work)/'chamber-single-strong.json';file.write_bytes(source)
    result=subprocess.run([sys.executable,'-S',str(root/'verify_chambers.py'),str(file)],check=True,capture_output=True).stdout
original=(root/'single-strong-exact.json').read_bytes()
assert result==original
print(result.decode().rstrip())
