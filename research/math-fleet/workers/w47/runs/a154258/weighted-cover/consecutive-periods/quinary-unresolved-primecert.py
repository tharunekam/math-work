"""Independently certify primitive quinary cofactors and any publicly known factors."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from urllib.parse import urlencode
from urllib.request import Request, urlopen

def gp(command):
    result=subprocess.run(["gp","-fq","-s","512M"],input=command+"\n",text=True,
                          capture_output=True,timeout=240,check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr[:300])
    return result.stdout.strip()

def public_factors(n):
    url="https://factordb.com/api?"+urlencode({"query":str(n)})
    try:
        request=Request(url,headers={"User-Agent":"A154258-mathematics-recheck/1.0"})
        with urlopen(request,timeout=15) as stream:
            payload=json.loads(stream.read(500000))
        rows=payload["factors"]
        result={}
        for value, exponent in rows:
            if not isinstance(value,str) or not value.isdecimal() or len(value)>len(str(n)):
                raise ValueError("invalid factor")
            f=int(value)
            if f<2 or not isinstance(exponent,int) or not 1<=exponent<=n.bit_length():
                raise ValueError("invalid exponent")
            result[f]=result.get(f,0)+exponent
        product=1
        for f,k in result.items(): product*=f**k
        if product!=n: raise ValueError("product differs")
        return sorted(result.items()),"verified product from public factor table"
    except Exception as error:
        return [(n,1)],type(error).__name__+": "+str(error)[:180]

def certify(n,path):
    if gp(f"print(isprime({n}))")!="1": return None
    certificate=gp(f"print(primecert({n}))")
    path.write_text(certificate+"\n")
    verdict=gp(f'C=read("{path.name}");print(if(type(C)=="t_INT",C=={n},C[1][1]=={n}));print(primecertisvalid(C))')
    if verdict.splitlines()!=["1","1"]: raise ValueError("failed root or ECPP replay")
    return hashlib.sha256(path.read_bytes()).hexdigest()

rows=json.loads(Path(sys.argv[1]).read_text())
out=[]
for row in rows:
    n=int(row["rem"])
    pieces,source=public_factors(n)
    record={"T":row["T"],"remainder":str(n),"source":source,"pieces":[]}
    for j,(piece,e) in enumerate(pieces):
        path=Path(f"q5-{row['T']}-{j}.gp")
        try: digest=certify(piece,path)
        except subprocess.TimeoutExpired: digest=None
        record["pieces"].append({"n":str(piece),"e":e,"certificate":path.name if digest else None,"sha256":digest})
    print(json.dumps(record),flush=True)
    if row["T"]==3750 and any(z["certificate"] is None for z in record["pieces"]):
        raise ValueError("required 62-digit primitive certificate missing")
    out.append(record)
Path("result.json").write_text(json.dumps(out,indent=2)+"\n")
