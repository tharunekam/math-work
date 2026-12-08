'use strict';
const fs=require('node:fs'),path=require('node:path'),make=require('./render-uncapped-eleven-traversal.js');
function optimized(i,b,count=10){
 const root='UncappedTree'+String(i).padStart(3,'0'),ns='Erdos132.UncappedEleven.Tree'+i;
 const original=make(i,b,count),normal=new Map(original);
 const nodes=normal.get(root+'Nodes'),table='UncappedQuick'+i+'Rows';
 const rr='(extended '+i+' Erdos132.SixPinClique.bank'+i+')';
 let source='import UncappedElevenSparseTraversal\nimport '+root+'Nodes\nnamespace '+ns+'\nopen Erdos132.SixPinClique Erdos132.UncappedEleven Erdos132.UncappedEleven.SparseTraversal\n';
 const vals=new Map();for(const match of nodes.matchAll(/^def node(\d+) : State := ⟨\[([^\]]*)\]/gm))vals.set(+match[1],match[2]?match[2].split(',').map(Number):[]);
 if(!vals.size)throw Error('nodes not identified');
 for(const q of b.stars){const row=b.pairs.filter(e=>e[0]===q).map(e=>'('+e[1]+','+e[2]+')');source+='def row'+q+' : Row := ['+row.join(',')+']\ntheorem cert'+q+' : valid '+rr+' '+q+' row'+q+'=true := by decide\n';}
 source+='end '+ns+'\n';
 const out=[[root+'Nodes',nodes],[table,source]];
 for(const [name,text]of original){if(name===root+'Nodes')continue;
  if(name.endsWith('Closed')){out.push([name,text]);continue;}
  let t=text.replace('namespace '+ns,'import '+table+'\nnamespace '+ns)
   .replace('open Erdos132.SixPinClique Erdos132.UncappedEleven\n','open Erdos132.SixPinClique Erdos132.UncappedEleven Erdos132.UncappedEleven.SparseTraversal\n');
  t=t.replace(/^theorem step(\d+) : successors ([^\n]+?) node\1=(.+) := by decide$/gm,(_,id,bank,children)=>{
    const row=vals.get(+id).map(x=>'row'+x);return 'theorem step'+id+' : quick '+bank+' node'+id+' ['+row.join(',')+']='+children+' := by decide';});
  t=t.replace(/(theorem safe(\d+) : [^\n]+? := by)\n  unfold safe\n  rw \[step\2\]/g,(_,head,id)=>{
   const vs=vals.get(+id),row=vs.map(x=>'row'+x).join(','),proof=vs.reduceRight((t,x)=>'(Rows.cons cert'+x+' '+t+')','Rows.nil');
   return head+'\n  apply quick_safe (rows:=['+row+']) '+proof+'\n  rw [step'+id+']';});
  out.push([name,t]);
 }return out;
}
module.exports=optimized;
if(require.main===module){const bank=JSON.parse(fs.readFileSync(path.join(__dirname,'six-pin-banks.json'),'utf8')),i=Number(process.argv[2]);for(const [name,s] of optimized(i,bank[i],Number(process.argv[4]||10)))fs.writeFileSync(path.join(process.argv[3],name+'.lean'),s);}
