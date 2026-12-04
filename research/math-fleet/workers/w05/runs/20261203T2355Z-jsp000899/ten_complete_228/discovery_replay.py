"""Reproduce the two missing-pattern discoveries using only primes 23 and 37."""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
from verify import WORDS,run
D=Path(__file__).resolve().parent

def main():
    with tempfile.TemporaryDirectory() as s:
        t=Path(s);exe=t/'generate';canon=t/'canonical_exe'
        for src,bin in [(D/'finite_field.cpp',exe),(D/'canonical.cpp',canon)]:subprocess.run(['g++','-std=c++20','-O3',str(src),'-o',str(bin)],check=True)
        known={z['word'] for z in json.loads((D/'catalog.json').read_text()) if z['family']!='new'};assert len(known)==226;found=[];stats=[]
        for prime in (23,37):
            with (t/'raw').open('wb') as f:v=subprocess.run([str(exe),str(prime)],stdout=f,stderr=subprocess.PIPE,check=True)
            c=subprocess.run([str(canon),str(t/'raw'),str(t/'canon')],capture_output=True,check=True);rows=(t/'canon').read_text().splitlines();tens={z.split()[1] for z in rows if z.startswith('10 ')};found.append(tens-known);stats.append({'prime':prime,'generation_summary':v.stderr.decode().strip(),'canonical_summary':c.stderr.decode().strip(),'canonical_file_sha256':hashlib.sha256((t/'canon').read_bytes()).hexdigest()})
        common=sorted(set.intersection(*found));assert set(common)==set(WORDS)
        return {'prime_runs':stats,'known_ten_patterns':len(known),'two_common_new_words':common}

if __name__=='__main__':print(json.dumps(main(),indent=2))
