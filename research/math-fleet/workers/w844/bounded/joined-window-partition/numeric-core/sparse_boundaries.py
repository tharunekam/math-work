"""Encode intermediate sieve boundaries as sparse subtractions from the genuine mask."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,sys
base=Path(__file__).resolve().parent
cli=argparse.ArgumentParser()
cli.add_argument('destination',type=Path)
cli.add_argument('groups',nargs='+')
args=cli.parse_args()
subprocess.run([sys.executable,base/'compose_micro.py',args.destination,*args.groups],check=True)
text=args.destination.read_text()
state_env={'__file__':str(base/'row_numbers.py')}
src=(base/'row_numbers.py').read_text().split('rows=[]')[0].replace('(ix+1)%48==0','True')
exec(compile(src,'<original segment replay>','exec'),state_env)
states={j:state_env['run'](983040+32768*j,32768)[1] for j in (0,1)}
def digest(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
original=digest(text)
needle='private def intermediateRough (primes : List Nat) (r : Nat) : Nat :='
assert text.count(needle)==1
helper="""private def removedBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, code => (1 <<< (code % 32768)) + removedBits n (code / 32768)

"""
text=text.replace(needle,helper+needle)
records=[]
for slug in args.groups:
 j,i=map(int,slug.split('_')); ss=states[j]
 before_start=text.index('namespace Micro'+slug+'\n')
 before_end=text.index('end Micro'+slug+'\n',before_start)
 section=text[before_start:before_end]
 count=0
 for match in list(re.finditer(r'^private def ([rm])(\d+) := (intermediate(?:Rough|Mask) .*? ([^ \n]+))$',section,re.M)):
  field,k,prior,last=match[1],int(match[2]),match[3],match[4]
  a=48*i+(k-1)*6;b=a+6
  index=1 if field=='r' else 2
  u,v=ss[a][index],ss[b][index];assert (v & u)==v
  delta=u^v
  ids=[]
  while delta:
   bit=delta & -delta;delta^=bit;ids.append(bit.bit_length()-1)
  packed=sum(value<<(15*n) for n,value in enumerate(ids))
  if len(ids)==0: replacement=last
  elif len(ids)<=230: replacement=f'{last} - removedBits {len(ids)} 0x{packed:x}'
  else: continue
  assert u-sum(1<<pos for pos in ids)==v and all(x<32768 for x in ids)
  new=match[0].replace(':= '+prior,':= '+replacement)
  assert section.count(match[0]+'\n')==1
  section=section.replace(match[0]+'\n',new+'\n')
  records.append({'segment':j,'group':i,'unit':k,'boundary':field,'deleted':len(ids)})
  count+=1
 text=text[:before_start]+section+text[before_end:]
args.destination.write_text(text)
final=digest(text)
assert final['bytes']<=524288
(base/'sparse-boundaries.json').write_text(json.dumps({'input':original,'source':final,'groups':args.groups,'replacements':records,'rule':'Every boundary is checked by the following original block proposition: sparse data are computational witnesses only.'},indent=2)+'\n')
print(final,len(records))
