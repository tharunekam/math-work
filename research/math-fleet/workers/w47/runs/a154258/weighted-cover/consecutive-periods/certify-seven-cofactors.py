"""Produce and independently replay ECPP certificates for two seven-primary cofactors."""
from pathlib import Path
import hashlib
import subprocess

numbers = (
    7197108309638972949020920202934083308037422199,
    236738594118002062985369671622202815290141553094185076152490989341,
)

def gp(program):
    run = subprocess.run(["gp", "-fq", "-s", "512M"], input=program + "\n",
                         capture_output=True, text=True, check=True)
    if run.stderr.strip():
        raise RuntimeError(run.stderr)
    return run.stdout.strip()

for i, n in enumerate(numbers):
    if gp(f"print(isprime({n}))") != "1":
        raise ValueError(f"isprime rejected {n}")
    certificate = gp(f"print(primecert({n}))")
    if not certificate:
        raise ValueError("empty PARI certificate")
    path = Path(f"seven-cofactor-{i}.gp")
    path.write_text(certificate + "\n")
    # Check that the independent validator's object is rooted at the desired n.
    # A PARI ECPP certificate is a vector of rows [N,t,s,a,P].
    program = (f'C=read("{path.name}");'
               f'print(if(type(C)=="t_INT", C=={n}, C[1][1]=={n}));'
               'print(primecertisvalid(C))')
    verdict = gp(program).splitlines()
    if verdict != ["1", "1"]:
        raise ValueError(f"invalid certificate for {n}: {verdict}")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    print(f"n={n} isprime=1 root=1 primecertisvalid=1 sha256={digest}")
    print(f"certificate={certificate}")
