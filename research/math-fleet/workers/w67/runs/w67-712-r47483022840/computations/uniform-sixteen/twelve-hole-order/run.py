"""From the order-five prelude to all thirteen-point systems with E at least 172."""
import json,os,subprocess,sys
from pathlib import Path
from layers import R,layer,labels,filter_input,records
def build():
 for cc,std,src,name in [('cc','c11',['enumerate.c','emit.c'],'enumerate'),('cc','c11',['enumerate-stream.c','emit-stream.c'],'enumerate-stream'),('cc','c11',['joint-filter.c'],'joint-filter'),('c++','c++17',['unique.cpp'],'unique')]:
  subprocess.run([cc,'-O3','-std='+std,*src,'-o',name],cwd=R,check=True)
def lower():
 s10=layer(9,73,labels(9,[52,53,54]))+filter_input(10,[74,75])
 s11=layer(10,100,s10)+filter_input(11,[101,102]);del s10
 s12=layer(11,133,s11)+filter_input(12,[134,135,136]);del s11
 assert layer(12,172,s12)==b''
 assert records==json.loads((R/'lower-receipt.json').read_text())
def upper():
 records.clear()
 for e in range(173,177):
  minimum=(10*e+12)//13
  parents=filter_input(12,range(minimum,137))
  assert layer(12,e,parents)==b''
 f=R/'upper-receipt.json'
 if f.exists():assert records==json.loads(f.read_text())
 else:f.write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':
 build()
 if sys.argv[1:]==['upper']:
  upper()
 else:
  prelude=subprocess.run([sys.executable,str(R/'prelude.py')],cwd=R,capture_output=True,check=True)
  assert json.loads(prelude.stdout)==json.loads((R/'prelude-check.json').read_text())
  print('ordinary prelude reproduced',flush=True);lower();upper()
