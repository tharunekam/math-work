"""Extract inclusion-minimal globally source-RUP contradictions from the exact 44 unit slices."""
from pathlib import Path
import gzip,hashlib,json,struct,subprocess,sys,tempfile
R=Path(__file__).resolve().parents[1];D=Path(__file__).resolve().parent
source=(R/'original_tree.cpp').read_text().split('int main(int argc,char **argv)')[0]
mark='    explicit Search(';assert source.count(mark)==1
source=source.replace(mark,'''    void prime() { if (!units()) throw std::logic_error("global empty premise conflicts"); }
    bool contradicted(const std::vector<int>& prescribed) {
        auto back=trail.size();
        for(int l:prescribed)if(!enqueue(l)){undo(back);return true;}
        bool clash=!units();undo(back);return clash;
    }
'''+mark)
source='#include <algorithm>\n#include <random>\n'+source+'''int main(int argc,char**argv) {
 std::ifstream f(argv[1]); Search v(0);v.input(f);v.prime();
 std::string line;std::mt19937 rng(11706);
 while(std::getline(std::cin,line)){
  std::istringstream stream(line);std::vector<int> orig;int lit;while(stream>>lit)orig.push_back(lit);
  if(!v.contradicted(orig))throw std::logic_error("source slice does not unit-close");
  auto best=orig;
  for(unsigned n=0;n<20;++n){
   auto g=orig,order=orig;
   if(n==1)std::reverse(order.begin(),order.end());
   else if(n>1)std::shuffle(order.begin(),order.end(),rng);
   for(auto pivot:order){std::vector<int> q;for(int l:g)if(l!=pivot)q.push_back(l);if(v.contradicted(q))g=std::move(q);}
   if(g.size()<best.size()||(g.size()==best.size()&&g<best))best=g;
  }
  if(!v.contradicted(best))throw std::logic_error("open result");
  for(int pivot:best){auto q=best;q.erase(std::find(q.begin(),q.end(),pivot));if(v.contradicted(q))throw std::logic_error("not minimal");}
  for(int lit:best)std::cout<<lit<<" ";std::cout<<"\\n";
 }
}
'''
sha=lambda x:hashlib.sha256(x).hexdigest();data=json.loads(gzip.decompress((D/'full-256-slices.json.gz').read_bytes()));parent=data['parent_original_guard']
r=gzip.decompress((R/'whole-verified/frontier6.ptree.gz').read_bytes());assert sha(r)==data['original_sha256']
arr=[]
for index,(i,j,extra,h) in enumerate(data['cuts']):
 if j-i==1:
  assert r[2*i:2*j]==b'\0\0' and sha(r[2*i:2*j])==h
  arr.append((index,i,parent+extra))
assert len(arr)==44
frm=R/'input/inputs/formula.cnf';assert sha(frm.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
with tempfile.TemporaryDirectory() as tmp:
 t=Path(tmp);cpp=t/'min.cpp';cpp.write_text(source);exe=t/'min'
 subprocess.run(['g++','-std=c++20','-O3',str(cpp),'-o',str(exe)],check=True)
 inp=''.join(' '.join(map(str,g))+'\n' for _,_,g in arr)
 z=subprocess.run([str(exe),str(frm)],input=inp,capture_output=True,text=True,check=True)
 trimmed=[list(map(int,l.split())) for l in z.stdout.splitlines()];assert len(trimmed)==len(arr)
sys.path.insert(0,str(R/'strengthened'));from emit_hinted import leaf
entries=[];ns='Green17FastPropagation.F6.Hinted.FrontierSixTerminalUnits';suffix='\nend '+ns+'\n';prefix='import F6HintedRows\nnamespace '+ns+'\nopen Green17FastPropagation Green17FastPropagation.F6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n';chunks=[]
for j,((idx,start,full),g) in enumerate(zip(arr,trimmed)):
 assert set(g)<=set(full);n,bits=leaf(g,[])
 lits='['+', '.join('('+str(abs(k)-1)+','+('true' if k>0 else 'false')+')' for k in g)+']'
 key='unit'+str(idx);body='def '+key+'Guard : List Lit := '+lits+'\n\ntheorem '+key+' : Excluded '+key+'Guard :=\n  exclude_tree _ (.leaf '+str(n)+' '+str(bits)+') (by decide +kernel)\n'
 chunks.append(body);entries.append(dict(slice=idx,original_u16_offset=start,full_input=full,guard=g,source_unit_rows=n,packed_ticket=str(bits)))
assert len({a['slice'] for a in entries})==44
names=['unit'+str(r['slice']) for r in entries]
family="""
private theorem consFamily {h : List Lit} {t : List (List Lit)}
    (head : Excluded h) (tail : ∀ g ∈ t, Excluded g) : ∀ g ∈ h :: t, Excluded g := by
  intro g mem
  rcases List.mem_cons.mp mem with eq | rest
  · subst g
    exact head
  · exact tail g rest

private theorem emptyFamily : ∀ g ∈ ([] : List (List Lit)), Excluded g := by
  intro g mem
  cases mem
"""
family+='\ndef terminalGuards : List (List Lit) := ['+', '.join(v+'Guard' for v in names)+']\n'
family+='\ntheorem allFortyFour : ∀ g ∈ terminalGuards, Excluded g :=\n  '+''.join('consFamily '+n+' (' for n in names)+'emptyFamily'+')'*len(names)+'\n\n#print axioms allFortyFour\n'
(D/'F6AllTerminalUnits.lean').write_text(prefix+'\n'.join(chunks)+'\n'+family+suffix)
hard=[i for i,(_,_,full) in enumerate(arr) if all(v<0 for v in full[len(parent):len(parent)+5])];assert len(hard)==4
(D/'F6LastFourUnits.lean').write_text(prefix+'\n'.join(chunks[i] for i in hard)+'\n'+'\n'.join('#print axioms unit'+str(entries[i]['slice']) for i in hard)+suffix)
(D/'44-source-units.json').write_text(json.dumps(dict(original_formula_sha256=sha(frm.read_bytes()),whole_original_postfix_sha256=sha(r),selector_sha256=sha(source.encode()),total=44,total_original_rows=sum(e['source_unit_rows'] for e in entries),all_lean_sha256=sha((D/'F6AllTerminalUnits.lean').read_bytes()),last_four_lean_sha256=sha((D/'F6LastFourUnits.lean').read_bytes()),last_five_blue_subcases=[entries[i]['slice'] for i in hard],entries=entries),indent=2)+'\n')
print('guard sizes',min(map(len,trimmed)),max(map(len,trimmed)),'rows',sum(e['source_unit_rows'] for e in entries),'last',hard,flush=True)

