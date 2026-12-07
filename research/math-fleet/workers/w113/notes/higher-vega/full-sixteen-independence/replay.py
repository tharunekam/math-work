"""Construct the full capacity domain and verify every polarized physical cost exactly."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, tempfile
from geometry import generate
here = Path(__file__).resolve().parent
proof = json.loads(Path(sys.argv[1]).read_bytes()) if len(sys.argv) > 1 else json.loads((here/'certificate-21-61.json').read_bytes())
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    vertices = work/'generators.txt'
    generate(*proof['cap'], vertices)
    assert hashlib.sha256(vertices.read_bytes()).hexdigest() == proof['vertices_sha256']
    orders = work/'orders.txt'
    orders.write_text(str(len(proof['rules']))+'\n'+''.join(' '.join(map(str, [tickets]+order))+'\n' for tickets,order in proof['rules']))
    exe = work/'verify'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-UNDEBUG', here/'verify-orders.cpp', '-o', exe], check=True)
    result = json.loads(subprocess.check_output([exe, vertices, orders]))
    assert result == proof['checked']
    print(json.dumps(result))
