"""Compile in a temporary directory, then check each fixed high-order case."""
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CASES=[
    (30,30,30,300),
    (40,40,40,384),
    (50,50,50,384),
    (60,60,60,384),
    (75,75,75,300),
    (100,100,100,256),
    (40,40,43,384),
    (40,43,63,384),
    (50,50,55,384),
    (50,60,90,384),
    (60,65,100,300),
    (75,75,100,256),
    (100,101,104,220),
]
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        executable=Path(tmp)/'scalar'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'high_order_scalar.cpp'),'-lgmpxx','-lgmp','-o',executable],check=True)
        for case in CASES:
            subprocess.run([executable,*map(str,case)],check=True)
