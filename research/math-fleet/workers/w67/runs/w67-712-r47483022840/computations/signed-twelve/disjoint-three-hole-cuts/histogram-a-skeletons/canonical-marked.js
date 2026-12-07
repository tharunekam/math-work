function canonicalizeMarkedLowA(groups){
 function permute(arr){return arr.length?arr.flatMap((v,i)=>permute(arr.filter((_,j)=>i!==j)).map(tail=>[v,...tail])):[[]];}
 return groups.map(group=>{
   const [ic,iq,ip]=group.isolates,blocks=[
     [0,1].slice(0,ic),[0,1].slice(ic),[2,3,4,5].slice(0,iq),[2,3,4,5].slice(iq)
   ];
   let perms=[[]];for(const block of blocks)perms=perms.flatMap(prefix=>permute(block).map(suffix=>prefix.concat(suffix)));
   const unique=new Map();
   for(const item of group.marked){
     let canonical=null;
     for(const perm of perms){
       const oldToNew=Array(6);for(let i=0;i<6;i++)oldToNew[perm[i]]=i;
       function relabel(word){let mask=0;for(let i=0;i<6;i++)if(word>>i&1)mask|=1<<oldToNew[i];return mask;}
       const rows=perm.map(i=>relabel(item.rows[i])),parts=item.holes.map(h=>relabel(h&63)).sort((a,b)=>a-b);
       const candidate=rows.join(",")+"|"+parts.join(",");
       if(canonical===null||candidate<canonical)canonical=candidate;
     }
     if(!unique.has(canonical))unique.set(canonical,item);
   }
   return {isolates:group.isolates,orbits:unique.size,keys:[...unique.keys()].sort(),marked:[...unique.values()]};
 });
}
module.exports=canonicalizeMarkedLowA;
