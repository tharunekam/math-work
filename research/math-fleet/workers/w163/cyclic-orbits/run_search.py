"""Regenerate all finite sign certificates with a fixed seed for each size."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

here=Path(__file__).resolve().parent
cases=[(5,4),(6,4),(7,4),(8,4),(9,4)]+[(n,5) for n in range(10,18)]
with tempfile.TemporaryDirectory(prefix='w163-cyclic-exp-') as temp:
    binary=Path(temp)/'cyclic_search'
    subprocess.run(['c++','-O3','-std=c++17',str(here/'cyclic_search.cpp'),'-o',str(binary)],check=True)
    def one_case(pair):
        n,k=pair
        settings=[n,k,6,20000,16100+17*n+k,int(n<=6)]
        out=subprocess.check_output([str(binary),*map(str,settings)],text=True)
        row=json.loads(out);row['arguments']=settings
        print(n,k,row['rainbow_lower_units'],row['minimum_found_units'],row['denominator'],flush=True)
        return row
    with ThreadPoolExecutor(max_workers=2) as executor:
        results=list(executor.map(one_case,cases))
(here/'certificates.json').write_text(json.dumps(results,indent=2)+'\n')
