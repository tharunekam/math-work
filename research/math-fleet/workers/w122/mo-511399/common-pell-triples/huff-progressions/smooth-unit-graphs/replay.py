import argparse,json,pathlib,subprocess,tempfile
P=pathlib.Path(__file__).resolve().parent
fixtures=json.loads((P/'checkpoint.json').read_text())
def run(*args,cwd):
 subprocess.run(list(map(str,args)),cwd=cwd,check=True)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--quick',action='store_true');args=ap.parse_args()
 with tempfile.TemporaryDirectory() as tmp:
  t=pathlib.Path(tmp)
  for name in ['smooth-unit-source','unit-edges','abc-radical','unit-rad-edges']:
   run('c++','-std=c++17','-O3',P/(name+'.cpp'),'-o',t/name,cwd=t)
  for expected in fixtures:
   if 'prime_count' in expected:
    n=expected['prime_count']
    if args.quick and n!=5:continue
    abc=f'unit-abc-{n}.tsv';run(t/'smooth-unit-source',n,10**12,abc,cwd=t)
    run(t/'unit-edges',abc,f'unit-edges-{n}.tsv',cwd=t)
    run('python3',P/'unit-charts.py',n,cwd=t);actual=json.loads((t/f'unit-result-{n}.json').read_text());actual.pop('rich_systems')
   else:
    H=expected['radical_bound']
    if args.quick and H!=1000:continue
    abc=f'all-rad-{H}.tsv';run(t/'abc-radical',H,10**12,abc,cwd=t)
    run(t/'unit-rad-edges',H,abc,f'unit-radedges-{H}.tsv',cwd=t)
    run('python3',P/'unit-rad-charts.py',H,cwd=t);actual=json.loads((t/f'unit-radresult-{H}.json').read_text())
   assert actual==expected
if __name__=='__main__':main()
