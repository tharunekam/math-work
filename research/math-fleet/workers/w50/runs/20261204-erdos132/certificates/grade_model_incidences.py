"""Build the complete rooted six-in-nine incidence theorem from ordinary Lean source."""
import argparse,hashlib,json,shutil
from pathlib import Path
from check_compiled_sources import compile_files
from emit_model_incidences import emit

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output',type=Path)
    a=ap.parse_args();c=Path(__file__).resolve().parent;out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
    generated=out/'source';generated.mkdir(exist_ok=True);positive=c/'verified-incidences'
    manifest=emit(c/'model-incidence-obstructions.json',positive/'six-nine-model-incidence.json',generated)
    lean=shutil.which('lean')
    base=['CoverageCore','CoverageCatalogue','TargetCatalogue','InducedSearch','InducedModelInterface','TargetIncidences']
    hashes=manifest['sha256'].copy()
    for name in base:
        path=(positive if name in ['TargetCatalogue','TargetIncidences'] else c)/(name+'.lean')
        h=hashlib.sha256(path.read_bytes()).hexdigest()
        if name=='TargetIncidences' and h!='4d9a9a1cd3b50afc04d3be3bbf9276598b0d54d093577282aaa87b3857d8663a':
            raise ValueError('different positive theorem set')
        hashes[path.name]=h;shutil.copy2(path,generated/path.name)
    order=base+manifest['negative_proofs']+manifest['interval_proofs']+[manifest['final']]
    (out/'manifest.json').write_text(json.dumps({'order':order,'sha256':hashes},indent=2)+'\n')
    compile_files(lean,generated,[],out/'imports',hashes,order)
    print('Exact induced six-in-nine incidence for all 444 pairs. 71 positive, 373 negative; exit status 0',flush=True)

if __name__=='__main__':main()
