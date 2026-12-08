'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
function render(banks,clique,bound,weights,standalone){
 const base=standalone.slice(0,standalone.indexOf('namespace Erdos132'));
 const original=clique.slice(clique.indexOf('structure PairColor'),clique.indexOf('structure State'));
 const core=base+'namespace Erdos132.SixPinClique\n'+original+'end Erdos132.SixPinClique\n'+bound.slice(bound.indexOf('namespace Erdos132'))+'\nend\n\n';
 const all={'UncappedPairBoundCore':core};
 all.UncappedPairWeights='module\nprelude\npublic import UncappedPairBoundCore\npublic import Init.Data.Bool\npublic import Init.Omega\n@[expose] public section\nnoncomputable section\n'+weights.slice(weights.indexOf('namespace Erdos132'))+'\nend\n\n';
 const bank=(i,b)=>'def b'+i+' : Bank := ⟨['+[...b.base].join(',')+'],['+b.stars.join(',')+'],[]⟩\n';
 for(const [name,width,scalar] of [['UncappedPairBound',6,false],['UncappedScalar',20,true]]){
  for(let lo=0;lo<banks.length;lo+=width){
   const n=name+String(lo).padStart(3,'0'),scope='Erdos132.UncappedPairBound.'+(scalar?'Scalar':'Tests');
   const flags=scalar?'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n':'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n';
   let t='module\nprelude\npublic import '+(scalar?'UncappedPairWeights':'UncappedPairBoundCore')+'\n@[expose] public section\nnoncomputable section\n'+flags+'namespace '+scope+'\nopen Erdos132.SixPinClique\n';
   for(let i=lo;i<Math.min(banks.length,lo+width);i++){
    const b=banks[i],max=[0,1,2,3,4].map(c=>Math.max(0,...b.stars.map(s=>[0,1,2,3,4,5].filter(j=>Math.floor(s/5**j)%5===c).length)));
    if(scalar&&max.some((v,c)=>[...b.base].filter(x=>+x===c).length+2*v+1>13))continue;
    t+=bank(i,b);
    if(scalar)t+='def m'+i+' (c : Nat) : Nat := ['+max.join(',')+'][c]?.getD 6\n';
    t+='theorem row'+i+' : checked b'+i+' '+i+'=true := '+(scalar?'checked_of_bounded _ _ m'+i+' (by decide)':'by decide')+'\n#print axioms '+scope+'.row'+i+'\n';
   }
   all[n]=t+'end '+scope+'\nend\n\n';
  }
 }
 return all;
}
module.exports=render;
if(require.main===module){
 const read=n=>fs.readFileSync(path.join(__dirname,n),'utf8'),out=process.argv[2],results=render(JSON.parse(read('six-pin-banks.json')),read('SixPinClique.lean'),read('UncappedPairBound.lean'),read('UncappedPairWeights.lean'),read('UncappedStarBoundCore.lean'));
 if(!out)throw Error('Provide an output directory');fs.mkdirSync(out,{recursive:true});
 const receipt=JSON.parse(read('uncapped-eight-pair-bound-stock.json'));
 for(const r of receipt.records){const filename=r.cmd.at(-1),body=results[filename.slice(0,-5)],hash=crypto.createHash('sha256').update(body).digest('hex');if(r.source_sha256!==hash)throw Error('Source digest mismatch in '+filename);fs.writeFileSync(path.join(out,filename),body);}
 console.log(receipt.records.length+' accepted-module sources reproduced byte for byte');
}
