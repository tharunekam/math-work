"""Extract the geometric obstruction when the 127 and 146 signed line orbits are both imposed."""
from pathlib import Path
import json,subprocess,argparse
H=Path(__file__).resolve().parent
def main():
 p=argparse.ArgumentParser();p.add_argument('--single-run',type=Path,required=True);p.add_argument('--work',type=Path,required=True);a=p.parse_args();w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
 src=(a.single_run/'runner.mjs').read_text();before="if(t===0)throw Error('Expected nonzero signed line');"
 inject="""for(const u of [146,add(766,146),minus(766,146)])for(const v of [u,neg[u]]){
    if(D[v]>=0)throw Error('second orbit conflict');D[v]=766;nonshort[rep[v]]=1;
  }nonshort[rep[766]]=1;
 """
 assert src.count(before)==1;src=src.replace(before,inject+before);(w/'runner.mjs').write_text(src)
 (w/'tasks.json').write_text(json.dumps([{'direction':127,'total':765,'witness':[0,0,83,1629,47,316621,21246]}]))
 subprocess.run(['node','--max-old-space-size=120',str(w/'runner.mjs'),str(H/'direct-census.json'),str(w/'tasks.json'),str(w)],check=True)
if __name__=='__main__':main()
