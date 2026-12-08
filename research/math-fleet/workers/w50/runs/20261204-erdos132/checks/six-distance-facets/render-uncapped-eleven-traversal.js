'use strict';
const fs=require('node:fs'),path=require('node:path');
function traversal(i,b,capacity=40){
 const list=xs=>'['+xs.join(',')+']'; const nodes=[],levels=Array.from({length:6},()=>[]);
 const edges=b.pairs.slice();if(i===4)edges.unshift([2586,12882,0]);
 const next=(ss,cs)=>{
  const hit=[];for(const c of b.stars){if(ss.some(x=>x>=c))continue;
   const opts=ss.map(x=>edges.filter(e=>e[0]===x&&e[1]===c).map(e=>e[2]));
   function visit(j,w){if(j===opts.length){hit.push([ss.concat(c),cs.concat(w)]);return;}
    for(const hue of opts[j])visit(j+1,w.concat(hue));}visit(0,[]);
  }return hit;
 };
 function tree(ss,cs){
  const n={id:nodes.length,ss,cs,children:[]};nodes.push(n);levels[ss.length].push(n);
  if(ss.length<5)for(const [ts,es] of next(ss,cs))n.children.push(tree(ts,es).id);
  return n;
 }tree([],[]);
 const ns='Erdos132.UncappedEleven.Tree'+i, bank='(extended '+i+' Erdos132.SixPinClique.bank'+i+')';
 const pre='namespace '+ns+'\nopen Erdos132.SixPinClique Erdos132.UncappedEleven\n';
 const srcs=[],ref='UncappedTree'+String(i).padStart(3,'0');
 let base='import UncappedElevenTraversal\nimport SixPinCliqueData\n'+pre;
 for(const n of nodes)base+='def node'+n.id+' : State := ⟨'+list(n.ss)+','+list(n.cs)+'⟩\n';
 base+='end '+ns+'\n';srcs.push([ref+'Nodes',base]);
 let prev=ref+'Nodes',chunk=0;
 for(const level of levels.slice().reverse()){
  for(let p=0;p<level.length;p+=capacity){let txt='import '+prev+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+pre;
   for(const n of level.slice(p,p+capacity)){
    const t='safe '+bank+' node'+n.id+' '+(5-n.ss.length);
    if(n.ss.length===5){txt+='theorem safe'+n.id+' : '+t+' := by unfold safe; decide\n';continue;}
    const ks=n.children.map(c=>'node'+c);
    txt+='theorem step'+n.id+' : successors '+bank+' node'+n.id+'='+list(ks)+' := by decide\n';
    txt+='theorem safe'+n.id+' : '+t+' := by\n  unfold safe\n  rw [step'+n.id+']\n  exact ';
    txt+=n.children.reduceRight((acc,v)=>'(all_cons safe'+v+' '+acc+')','all_nil')+'\n';
   }txt+='end '+ns+'\n';
   prev=ref+'Layer'+String(chunk++).padStart(3,'0');srcs.push([prev,txt]);
  }
 }
 const out='import '+prev+'\n'+pre+'theorem complete : checked '+bank+'=true := checked_of_safe _ safe0\nend '+ns+'\n#print axioms '+ns+'.complete\n';
 srcs.push([ref+'Closed',out]);return srcs;
}
module.exports=traversal;
if(require.main===module){const bank=JSON.parse(fs.readFileSync(path.join(__dirname,'six-pin-banks.json'),'utf8')),i=Number(process.argv[2]);for(const [name,src] of traversal(i,bank[i]))fs.writeFileSync(path.join(process.argv[3],name+'.lean'),src);}
