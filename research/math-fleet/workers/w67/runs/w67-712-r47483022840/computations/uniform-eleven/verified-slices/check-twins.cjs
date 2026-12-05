'use strict';
const fs=require('node:fs'), path=require('node:path');
function twinData(families){
 const n=11,factorial=k=>k<2?1:k*factorial(k-1),counts={},partitions={},extraSymmetries={};
 let total=0,three=null;
 for(const family of families){
  const ordinary=BigInt(family.ordinary_colex);
  function hit(i,j,k,row){
   if(i===j)return i===k?0:((row[i]>>k)&1);
   if(i===k)return (row[i]>>j)&1;
   if(j===k)return (row[j]>>i)&1;
   const [a,b,c]=[i,j,k].sort((x,y)=>x-y);
   return Number((ordinary>>BigInt(c*(c-1)*(c-2)/6+b*(b-1)/2+a))&1n);
  }
  for(const [i,o] of family.orbits.entries()){
   const classes=new Map();
   for(let a=0;a<n;a++){
    let slice='';
    for(let j=0;j<n;j++)for(let k=j;k<n;k++)slice+=hit(a,j,k,o.outgoing);
    if(!classes.has(slice))classes.set(slice,[]);
    classes.get(slice).push(a);
   }
   const blocks=[...classes.values()],sizes=blocks.map(x=>x.length).sort((a,b)=>b-a);
   const factor=sizes.reduce((a,v)=>a*factorial(v),1);
   // Every transposition within an equal-slice class preserves the symmetric
   // tensor in every coordinate; independent factors generate their direct product.
   if(o.stabilizer%factor)throw Error('invalid subgroup index');
   const index=o.stabilizer/factor;
   extraSymmetries[index]=(extraSymmetries[index]||0)+1;
   counts[sizes.length]=(counts[sizes.length]||0)+1;
   const key=sizes.join(',');
   partitions[key]=(partitions[key]||0)+1;
   if(sizes.length===3)three={skeleton:family.source_index,orbit:i,blocks,sizes};
   total++;
  }
 }
 return {isomorphism_types:total,distinct_slices:counts,twin_sizes:partitions,
         index_of_twin_permutation_subgroup:extraSymmetries,three_colour_example:three};
}
const families=Array.from({length:40},(_,i)=>JSON.parse(fs.readFileSync(path.join(process.argv[2],'ordinary-'+String(i).padStart(2,'0')+'.json'),'utf8')));
console.log(JSON.stringify(twinData(families),null,2));
