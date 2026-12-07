from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
def main():
 cells=[tuple(map(int,row.split())) for row in Path('dense_right_closed_chord_leaves.txt').read_text().splitlines()]
 assert all(0<=j<2**d and d<=20 and n in (2048,4096,8192) and m in (128,256,512) for d,j,n,m in cells)
 cells.sort(key=lambda t:t[1]<<(20-t[0]))
 indices=[(j<<(20-d),(j+1)<<(20-d)) for d,j,n,m in cells]
 assert indices[0][0]==0 and indices[-1][1]==1<<20 and all(a[1]==b[0] for a,b in zip(indices,indices[1:]))
 def run(cell):
  d,j,n,m=cell
  p=subprocess.run(['./dense_right_closed_chord','box','1',*map(str,(d,j,n,m,1))],text=True,capture_output=True)
  return p.returncode,(p.stdout+p.stderr).strip()
 with ThreadPoolExecutor(6) as pool,open('dense_right_closed_chord_final.log','w',buffering=1) as out:
  for cell,(status,line) in zip(cells,pool.map(run,cells)):
   print(*cell,status,line,file=out)
   if status or not line.startswith('PASS '):raise RuntimeError((cell,status,line))
 p=subprocess.run(['./dense_right_closed_chord_seams'],input=Path('dense_right_closed_chord_leaves.txt').read_text(),text=True,capture_output=True)
 if p.returncode:raise RuntimeError((p.returncode,p.stdout,p.stderr))
 print('Exact physical chord cover of',len(cells),'cells.',p.stdout.strip())
if __name__=='__main__':main()
