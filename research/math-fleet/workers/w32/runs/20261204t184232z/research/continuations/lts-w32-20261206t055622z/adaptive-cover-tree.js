const fs=require('fs');
const branchCheck = function branchCheck(old,cur){
 const mod=(x,p)=>(x%p+p)%p, norm=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 function coverTree(A,block){
  const slots=block.flatMap(p=>{let s=1;while(s*s%p!==p-1)s++;return [[p,s],[p,-s]]}),res=(a,j)=>mod(a[0]+slots[j][1]*a[1],slots[j][0]),resA=A.map(a=>slots.map((_,j)=>res(a,j)));
  let nodes=0,leaves=[];
  function recurse(q){nodes++;let a=resA.find(a=>!q.some(([j,v])=>a[j]===v));if(!a){leaves.push(q.slice());return}for(let j=0;j<slots.length;j++)if(!q.some(([k])=>k===j))recurse([...q,[j,a[j]]]);}
  recurse([]);
  let canonical=new Map;
  for(let leaf of leaves){leaf.sort((a,b)=>a[0]-b[0]);canonical.set(JSON.stringify(leaf),leaf)}
  leaves=[...canonical.values()];
  const M=block.reduce((a,b)=>a*BigInt(b)**2n,1n);
  let weight=0n;for(let q of leaves){let J=q.reduce((a,[j])=>a*BigInt(slots[j][0]),1n);weight+=M/J}
  return {slots,nodes,leaves,weight:String(weight),denominator:String(M),test:a=>leaves.some(q=>q.every(([j,v])=>res(a,j)===v))};
 }
 const results=[];let points=0,checks=0;let seed=111;
 for(const sc of [...old.map(x=>({kind:"prior",A:x.A,B:x.B,n:x.n,R:x.R,blocks:x.blocks})),...cur.map(x=>({kind:"new",A:x.best.A,B:x.best.B,n:x.n,R:Math.ceil(Math.sqrt(x.best.height)),blocks:x.blocks}))]){
  const trees=sc.blocks.map(bl=>coverTree(sc.A,bl));let tested=[];
  if(sc.kind==="prior"){for(let x=-sc.R;x<=sc.R;x++)for(let y=-sc.R;y<=sc.R;y++)if(x*x+y*y<=sc.R**2)tested.push([x,y]);}else{tested=[...sc.A,...sc.B];for(let i=0;i<2000;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;let x=seed%(2*sc.R+1)-sc.R;seed=(Math.imul(seed,1664525)+1013904223)>>>0;let y=seed%(2*sc.R+1)-sc.R;tested.push([x,y])}}
  let full=0;
  for(let a of tested){let ok=true;for(let i=0;i<trees.length;i++){let direct=sc.A.every(b=>sc.blocks[i].some(p=>norm(a,b)%p===0));let got=trees[i].test(a);if(direct!==got)throw Error("tree mismatch");checks++;ok=ok&&got;}if(ok&&!sc.A.some(b=>b[0]===a[0]&&b[1]===a[1]))full++;points++}
  results.push({kind:sc.kind,n:sc.n,blocks:sc.blocks,tested:tested.length,full,trees:trees.map(({slots,nodes,leaves,weight,denominator})=>({slots,nodes,leaves,weight,denominator}))});
 }
 return {points,checks,results};
};
const old=JSON.parse(fs.readFileSync(process.argv[2],'utf8')); const cur=JSON.parse(fs.readFileSync(process.argv[3],'utf8')).results; console.log(JSON.stringify(branchCheck(old,cur),null,2));
