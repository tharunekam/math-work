"use strict";
// Partition-lattice inclusion/exclusion produces every labeled coefficient exactly.
function verify(){
 const facts=[1,1,2,6,24,120];
 function partitions(k){
   let out=[];
   function visit(i,blocks){
     if(i===k){if(blocks.every(b=>b.length>=2))out.push(blocks.map(b=>b.slice()));return;}
     for(let j=0;j<blocks.length;j++){blocks[j].push(i);visit(i+1,blocks);blocks[j].pop();}
     blocks.push([i]);visit(i+1,blocks);blocks.pop();
   }
   visit(0,[]);return out;
 }
 function perm(xs){return xs.length?xs.flatMap(x=>perm(xs.filter(y=>y!==x)).map(t=>[x,...t])):[[]];}
 function canonical(a){
   const idx=n=>Array.from({length:n},(_,i)=>i);
   function canonicalOriented(b){let best;for(const rows of perm(idx(b.length)))for(const cols of perm(idx(b[0].length))){
     const s=rows.map(i=>cols.map(j=>b[i][j]).join('')).join('/');
     if(best===undefined||s<best)best=s;
   }return best;}
   return [canonicalOriented(a),canonicalOriented(a[0].map((_,i)=>a.map(r=>r[i])))].sort()[0];
 }
 const wanted={
  3:[[[[3]],4]],
  4:[[[[2,0],[0,2]],3],[[[1,1],[1,1]],6],[[[2,2]],-36],[[[4]],36]],
  5:[[[[1,2],[2,0]],120],[[[2,1],[1,1]],240],[[[3,0],[0,2]],40],[[[3,2]],-960],[[[5]],576]]
 };
 const result={};
 for(const k of [3,4,5]){
   const counts=new Map(),ps=partitions(k);let pairs=0;
   for(const a of ps)for(const b of ps){
     const form=a.map(I=>b.map(J=>I.filter(i=>J.includes(i)).length));
     const mob=blocks=>blocks.reduce((x,c)=>x*((-1)**(c.length-1))*facts[c.length-1],1);
     const key=canonical(form);counts.set(key,(counts.get(key)||0)+mob(a)*mob(b));pairs++;
   }
   if(counts.size!==wanted[k].length)throw Error('unclassified connected or disconnected monomial');
   for(const [matrix,value]of wanted[k])if(counts.get(canonical(matrix))!==value)throw Error('wrong signed coefficient '+k);
   result[k]={orderedPartitionPairs:pairs,factorialDenominator:facts[k],numerators:Object.fromEntries([...counts].sort())};
 }
 return result;
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
