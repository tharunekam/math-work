"""Reconstruct and inventory the exact fourteen-file registration composition."""
from pathlib import Path
import argparse, hashlib, json, re

LEAVES = {'R1.H1':'Reduced','R1.H2.R1.H1':'PositiveBertini','R1.H2.R1.H2':'PositiveCount','R1.H2.R1.H3':'PositiveTransfer','R1.H3.R1.H1.R1.H1.R1.H1':'ArithmeticBertini','R1.H3.R1.H1.R1.H1.R1.H2':'ArithmeticCount','R1.H3.R1.H1.R1.H2':'ArithmeticSpecialization','R1.H3.R1.H1.R1.H3':'ArithmeticTransport','R1.H3.R1.H2':'ArithmeticTransfer'}
REDUCTIONS = ['R1','R1.H2.R1','R1.H3.R1','R1.H3.R1.H1.R1','R1.H3.R1.H1.R1.H1.R1']

def sha(data):return hashlib.sha256(data).hexdigest()
def blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def module(key):return 'OMAReductions/R_mo_361229_'+key.replace('.','_')
def composition():
 def close(r):
  args=[]
  for i in range(1,10):
   k=r+'.H'+str(i)
   if k in LEAVES:args.append('_root_.W29Leaf'+LEAVES[k]+'.OMA.solution')
   elif k+'.R1' in REDUCTIONS:args.append('('+close(k+'.R1')+')')
   else:break
  assert len(args)>=2
  return '_root_.OMA.'+module(r).split('/')[1]+'.main\n  '+'\n  '.join(a.replace('\n','\n  ') for a in args)
 deps='\n'.join('import W29Leaf'+n for n in LEAVES.values());return ('import OMAStatements.S_mo_361229\n'+deps+'\n\nnamespace W29Registered\n\n/-- Compose the five registered implications with all nine independently proved hypotheses. -/\ntheorem profinite_completion_domain_transfer : type_of% @_root_.OMA.S_mo_361229.main :=\n  '+close('R1').replace('\n','\n  ')+'\n\nend W29Registered\n\n#print axioms W29Registered.profinite_completion_domain_transfer\n').encode()

def isolated_leaf_edits(data, name):
 """Preserve the stock lexical scopes of Mathlib extensions.

 Lean resolves a private declaration by its original name inside its defining
 file. Its kernel name includes the module, preventing collisions upon import.
 """
 exported = b'theorem OMA.solution '
 assert data.count(exported) == 1
 declaration = re.compile(rb'^(?P<attributes>(?:@\[[^]\n]+\][ \t]+)*)(?:noncomputable )?(?:theorem|lemma|def|abbrev|instance) ')
 edits = []
 offset = 0
 depth = 0
 for line in data.splitlines(keepends=True):
  if not depth:
   match = declaration.match(line)
   if match:
    if line.startswith(exported):
     where = offset + len(b'theorem ')
     edits.append((where, where, (name+'.').encode()))
    else:
     where = offset + match.end('attributes')
     edits.append((where, where, b'private '))
  for token in re.finditer(rb'/-|-/|--', line):
   t = token.group()
   if t == b'--' and not depth: break
   if t == b'/-': depth += 1
   if t == b'-/':
    assert depth, 'unbalanced block comment'
    depth -= 1
  offset += len(line)
 assert depth == 0 and sum(x[2] != b'private ' for x in edits) == 1
 return edits

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--input',type=Path,required=True);ap.add_argument('--packet',type=Path,required=True);ap.add_argument('--freeze',action='store_true');a=ap.parse_args();out=a.packet;out.mkdir(exist_ok=True,parents=True);layout=json.loads((a.input/'filing-layout.json').read_bytes());rows={x['upstream_path']:x for x in layout['files']};assert len(rows)==14;manifest={};modules=[]
 for key in REDUCTIONS+list(LEAVES):
  leaf=key in LEAVES;path=('proofs/' if leaf else 'reductions/')+'mo-361229.'+key+'.lean';info=rows[path];data=(a.input/info['source']).read_bytes();assert info['bytes']==len(data) and info['sha256']==sha(data);edits=[];name='W29Leaf'+LEAVES[key] if leaf else module(key)
  if leaf and LEAVES[key] in ('PositiveBertini','PositiveCount','ArithmeticBertini','ArithmeticCount'):
   edits=isolated_leaf_edits(data,name)
  elif leaf:
   pos=data.index(b'\n')+1;assert data[:pos].startswith(b'import OMAReductions.');edits.append((pos,pos,('\nnamespace '+name+'\n').encode()));decl=b'theorem _root_.isReduced_congr';locations=list(re.finditer(re.escape(decl),data));assert len(locations)==(1 if LEAVES[key] in ('PositiveBertini','ArithmeticBertini') else 0)
   for m in locations:
    i=m.start()+len(b'theorem _root_.');edits.append((i,i,(name+'.').encode()))
   edits.append((len(data),len(data),('\nend '+name+'\n').encode()))
  new=data; last=len(data)+1
  for i,j,b in reversed(edits):assert 0<=i<=j<last;new=new[:i]+b+new[j:];last=i
  f=out/(name+'.lean');f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(new);modules.append(name);manifest[path]={'candidate_source':info['source'],'original_bytes':len(data),'original_sha256':sha(data),'original_git_blob':blob(data),'module':name.replace('/','.'),'output_path':name+'.lean','output_bytes':len(new),'output_sha256':sha(new),'output_git_blob':blob(new),'edits_as_zero_based_original_byte_ranges':[{'start':i,'end':j,'insert_ascii':b.decode()} for i,j,b in edits]};assert all(i==j for i,j,_ in edits)
 result=composition();(out/'probe.lean').write_bytes(result);mapping={'canonical_statement':{'path':'statements/mo-361229.lean','git_blob':'0ec1853d52ffe5390d61cb3945f2c1a89d3907ef'},'filing_layout_sha256':sha((a.input/'filing-layout.json').read_bytes()),'file_count':len(manifest),'reductions':5,'leaves':9,'modules_in_build_order':modules,'final_declaration':'W29Registered.profinite_completion_domain_transfer','final_source_sha256':sha(result),'original_byte_preservation':'The five reduction files are byte-for-byte exact. Every edit to the leaves is an insertion. Removing the listed byte-range insertions in ascending original-offset coordinates reconstructs every original leaf byte. Five leaves have a lexical outer namespace. Four leaves that extend Mathlib namespaces preserve their original lexical scopes and use file-private helpers with a module-specific public theorem name. Imported Mathlib absolute names are untouched.','files':manifest};encoded=(json.dumps(mapping,ensure_ascii=True,sort_keys=True,indent=2)+'\n').encode();fp=out/'composition-manifest.json'
 if a.freeze:fp.write_bytes(encoded)
 else:assert fp.read_bytes()==encoded,'composition bytes or mapping differ from frozen inputs'
 print('Checked',len(manifest),'registered sources and',sum(len(f['edits_as_zero_based_original_byte_ranges']) for f in manifest.values()),'wrapper insertions; manifest SHA-256',sha(encoded))
if __name__=='__main__':main()
