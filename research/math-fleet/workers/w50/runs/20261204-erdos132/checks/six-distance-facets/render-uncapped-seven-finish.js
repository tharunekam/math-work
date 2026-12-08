'use strict';
const fs=require('node:fs'),path=require('node:path');
function render(bank,retained,width=6){
 const result=[],ident=i=>'UncappedSevenTable'+String(i).padStart(2,'0');
 for(const [r,base]of bank.seven.entries()){
  const by=new Map();for(const [id,z,cs]of retained){
   if(id!==r||z.length!==3)continue;const k=(z[0]*131072+z[1])*5+Number(cs[0]);
   if(!by.has(k))by.set(k,{a:z[0],b:z[1],h:cs[0],tails:[]});
   by.get(k).tails.push([z[2],cs[1],cs[2]].map(Number));
  }
  const gs=[...by.entries()].sort((a,b)=>a[0]-b[0]).map(x=>x[1]);
  function tree(lo,hi){if(lo>=hi)return 'Tree.empty';const mid=Math.floor((lo+hi)/2);return '(Tree.node g'+mid+' '+tree(lo,mid)+' '+tree(mid+1,hi)+')';}
  const ns='Erdos132.UncappedSevenFinish.Table'+r,id=ident(r),pre='namespace '+ns+'\nopen Erdos132.UncappedSevenFinish\n';
  let head='import UncappedSevenFinish\n'+pre+'def base : List Nat := ['+[...base.word].join(',')+']\n';
  for(const [i,g]of gs.entries())head+='def g'+i+' : Group := ⟨'+[g.a,g.b,g.h].join(',')+',['+g.tails.map(t=>'⟨'+t.join(',')+'⟩').join(',')+']⟩\n';
  head+='def bank : Tree := '+tree(0,gs.length)+'\nend '+ns+'\n';result.push([id+'Data',head]);
  const blocks=[];for(let k=0;k<gs.length;k+=width){
   const chunk=id+'Part'+String(k).padStart(3,'0');blocks.push(chunk);let body='import '+id+'Data\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+pre;
   for(let i=k;i<Math.min(k+width,gs.length);i++)body+='theorem row'+i+' : rowOK base bank g'+i+'=true := by decide\n';
   result.push([chunk,body+'end '+ns+'\n']);
  }
  const parents=blocks.length?blocks:[id+'Data'];let end=parents.map(n=>'import '+n).join('\n')+'\nset_option maxRecDepth 100000\n'+pre+'theorem complete : graded base bank bank=true := by\n';
  end+=gs.length?'  change graded base bank '+tree(0,gs.length)+'=true\n  simp only [graded,'+gs.map((_,i)=>'row'+i).join(',')+',Bool.and_true]\n':'  rfl\n';
  result.push([id+'Complete',end+'end '+ns+'\n#print axioms '+ns+'.complete\n']);
 }return result;
}
module.exports=render;
if(require.main===module){const bank=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-anchor-word-banks.json'),'utf8')),report=require('./check-eleven-sparse-seven-four-hue.js')(bank,true);
 for(const [n,s]of render(bank,report.proof.acceptedLayers))fs.writeFileSync(path.join(process.argv[2],n+'.lean'),s);}
