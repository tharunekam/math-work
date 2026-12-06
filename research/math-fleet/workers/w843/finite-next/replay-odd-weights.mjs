import {readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";

function quotientReplay(row,primes,width) {
 const mod=(n,p)=>(n%p+p)%p,half=(r,p)=>mod((r+1)*((p+1)/2),p);
 const metrics={split_nodes:0,weighted_leaves:0,weighted_sites:0,verified_residue_entries:0,least_margin:null};
 if(width%2 || row.profile[0]!==0)throw Error("invalid parity normalization");
 const upper=width/2,remaining=primes.filter(p=>p!==2);
 function visit(node,phase){
  if(node.prime) {
   const p=node.prime;if(node.children.length!==p||phase.has(p)||!remaining.includes(p))throw Error("bad prime split");
   metrics.split_nodes++;
   for(let r=0;r<p;r++){const old=mod(2*r-1,p);if(half(old,p)!==r)throw Error("residue permutation failed");visit(node.children[old],new Map([...phase,[p,r]]));}
   return;
  }
  const points=node.sites.map(([n,w])=>{if(n%2!==1||!Number.isSafeInteger(w)||w<=0)throw Error("bad site");return [(n+1)/2,w]});
  if(points.some(([u])=>u<1||u>upper||[...phase].some(([p,r])=>u%p===r)))throw Error("half-site does not survive");
  metrics.weighted_leaves++;metrics.weighted_sites+=points.length;
  let cost=0n,total=points.reduce((s,[,w])=>s+BigInt(w),0n);
  for(const p of remaining) {
   if(phase.has(p))continue;
   const src=Array(p).fill(0n),dst=Array(p).fill(0n);
   for(let i=0;i<points.length;i++){const [u,w]=points[i],n=node.sites[i][0];src[n%p]+=BigInt(w);dst[u%p]+=BigInt(w);}
   for(let r=0;r<p;r++){if(src[r]!==dst[half(r,p)])throw Error("residue bucket changed its mass");metrics.verified_residue_entries++;}
   cost+=dst.reduce((a,b)=>a>b?a:b);
  }
  const margin=Number(total-cost);if(margin<1)throw Error("not a positive integral obstruction");
  metrics.least_margin=Math.min(metrics.least_margin??margin,margin);
 }
 visit(row.tree,new Map([[3,half(row.profile[1],3)],[5,half(row.profile[2],5)]]));
 return {...metrics,original_profile:row.profile,odd_profile:[half(row.profile[1],3),half(row.profile[2],5)],full_length:width,half_length:upper};
}

const [root, destination] = process.argv.slice(2);
const manifest=JSON.parse(readFileSync(join(root,"manifest.json")));
const witness=JSON.parse(readFileSync(join(root,"witness"+manifest.cutoff+".json")));
const rows=manifest.representatives.map(entry=>{
  const row=JSON.parse(readFileSync(join(root,"profiles",entry.label+".json")));
  const result=quotientReplay(row,witness.primes,manifest.length);
  if(result.weighted_leaves!==entry.leaves)throw Error("leaf count differs");
  return result;
});
writeFileSync(destination,JSON.stringify(rows,null,2)+"\n");
