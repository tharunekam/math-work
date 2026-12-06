// Node 18+. Usage: node non-template-review.js
const s=require('./non-template-code-results.json');
function review(s){
 // Independent enumeration: choose one vector from each antipodal pair by recursive search.
 let rows={},families=0,example=null;const bits=Array.from({length:16},(_,j)=>Array.from({length:4},(_,i)=>(j>>i)&1));
 function search(C,i){
  if(i<8){search(C.concat([i]),i+1);search(C.concat([15-i]),i+1);return}
  families++;
  let admissible=bits.filter(t=>C.every(a=>C.every(b=>t.some((x,j)=>bits[a][j]===x&&bits[b][j]===x))));
  // Enumerate ternary difference vectors and test realizability, instead of inserting pairwise differences.
  let count=0;for(let k=0;k<81;k++){let v=Array.from({length:4},(_,i)=>Math.floor(k/3**i)%3-1);
   if(C.some(a=>C.some(b=>v.every((x,j)=>bits[a][j]===bits[b][j]+x))))count++}
  let label=(admissible.length?"template":"non-template")+":"+count;rows[label]=(rows[label]||0)+1;
  if(!admissible.length&&count===39&&!example)example=C;
 }search([],0);
 if(families!==256||rows["non-template:39"]!==8||rows["non-template:45"]!==80||rows["non-template:47"]!==64||rows["template:27"]!==8||rows["template:39"]!==96)throw Error("classification mismatch");
 const mod=(a,p)=>(a%p+p)%p;let total=0,counts=[],pairs=0;
 for(const rec of s.records){let cs=[],H=new Map(),A=rec.A.map(z=>z.map(BigInt)),B=rec.B.map(z=>z.map(BigInt));
  if(A.length!==rec.n||B.length!==rec.n||new Set(rec.A.concat(rec.B).map(z=>z.join(","))).size!==2*rec.n)throw Error("size");
  for(const [x,y] of A)for(const [u,v] of B){let d=(x-u)*(x-u)+(y-v)*(y-v);if(!rec.blocks.every(ps=>ps.some(p=>d%BigInt(p)===0n)))throw Error("coverage");H.set(Number(d),(H.get(Number(d))||0)+1);pairs++}
  if(H.size!==rec.hist.length||rec.hist.some(([d,k])=>H.get(d)!==k))throw Error("hist");
  for(let k=0;k<2;k++){let ps=rec.blocks[k],rts=rec.ss.slice(4*k,4*k+4),single=new Map(),witness=null;
   for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
    let [x,y]=A[i],[u,v]=B[j],E=[];
    for(let l=0;l<4;l++)for(let sign of [1n,-1n]){let p=BigInt(ps[l]),r=BigInt(rts[l]);if(mod(r*r+1n,p)!==0n)throw Error("root");
     let a=mod(x+sign*r*y,p),b=mod(u+sign*r*v,p);if(a===b)E.push({slot:2*l+(sign===-1n?1:0),a:Number(a)})}
    if(E.length===1){let {slot,a}=E[0],old=single.get(slot);if(old&&old.a!==a&&!witness)witness=[old,{i,j,a,slot}];single.set(slot,{i,j,a,slot})}
   }
   if(!witness)throw Error("no simple certificate");cs.push(witness);total++;
  }counts.push({n:rec.n,blocks:rec.blocks,witnesses:cs})
 }return {families,rows,example,pairs,total,counts}
}
console.log(JSON.stringify(review(s),null,2));
