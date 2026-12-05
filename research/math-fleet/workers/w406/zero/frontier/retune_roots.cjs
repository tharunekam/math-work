"use strict";
// Choose a childless cutoff at the first formerly admissible factor and
// optimize its covering prices. Every proposed integer vector is checked
// by the original exact arithmetic and independent complete successor generator.
const path = require("node:path");
const {loadEvidence} = require("./replay_frontier.cjs");
function priceAt(s,w,z,tools,propose,multipliers=[1n,16n,256n]) {
 const b=BigInt(s.b),D=BigInt(s.D),xs=s.X.map(BigInt),K=6n*xs.reduce((r,x)=>r*x,1n);
 if(z<=b||z>BigInt(w.z))throw Error("invalid alternative cutoff");
 const baseH=BigInt(w.H),n=xs.length;
 const M=1n<<112n;
 const ceil=(a,b)=>(a+b-1n)/b;
 // Paying even one charge for the minimum possible prime at z costs at least 2/(z-1).
 // The test is only a cheap rejection when z is generated using some consuming factors.
 const consume=w.children.find(t=>BigInt(t.b)===z)?.X?.length <=n;
 if(consume&&(K-D)*(z-1n)<=2n*K)return null;
 for(const mul of multipliers){
  const H=baseH*mul,floor=ceil(2n*M,H-1n),buckets=[];
  const visit=(i,product,set)=>{
   if(i<n){
    visit(i+1,product,set);
    if(2n*product*xs[i]-1n<=H)visit(i+1,product*xs[i],set.concat(i));
    return;
   }
   if(!set.length)return;
   let v=2n*product;
   if(v<z+1n){let jump=(z+1n).toString(2).length-v.toString(2).length;if(jump>0)v<<=BigInt(jump);if(v<z+1n)v*=2n}
   for(;v<=H+1n;v*=2n){let q=v-1n;if(!tools.comp(q)){buckets.push({q,indices:set,j:0,target:ceil(2n*M,q-1n)});break}}
  };
  visit(0,1n,[]);
  // Normalize the smallest denominator before floating LP proposal to avoid underflow.
  // Repair all covering constraints by exact integers before checking the Lean predicate.
  const unit=1n<<44n,coefDen=z>2n?z-1n:1n;
  const normalized=buckets.map(t=>({q:1+Number(t.q-1n)/Number(coefDen),indices:t.indices,j:0}));
  const proposal=propose(s,1,1+Number(H-1n)/Number(coefDen),normalized,Number(unit));
  let a=proposal?proposal.slice(1).map(v=>v>0&&Number.isSafeInteger(v)?(BigInt(v)*M)/(unit*coefDen):floor):Array(n).fill(floor);
  a=a.map(x=>x<floor?floor:x);
  for(const t of buckets.sort((p,q)=>p.target>q.target?-1:1)){
    const sum=t.indices.reduce((acc,i)=>acc+a[i],0n);if(sum<t.target){const k=t.indices.reduce((i,j)=>a[i]>a[j]?i:j);a[k]+=t.target-sum;}
  }
  if(!tools.price(b,D,xs,z,H,M,a))return {z:String(z),H:String(H),M:String(M),a:a.map(String),unchangedCutoff:z===BigInt(w.z)};
 }
 return null;
}
function retuneZero(root,reader,tools,propose,multipliers=[1n,16n,256n]) {
 if(root.rows<2)return null;
 const s=root.state;
 Object.assign(reader,root.begin);
 const w=reader.step(s,root.parentZ),z=w.children.reduce((v,t)=>BigInt(t.b)<v?BigInt(t.b):v,BigInt(w.z));
 if(z<=BigInt(s.b)||tools.successor(BigInt(s.b),BigInt(s.D),s.X.map(BigInt),z).length!==0)throw Error("unexpected child cutoff");
 const row=priceAt(s,w,z,tools,propose,multipliers);
 if(!row)return null;
 const {unchangedCutoff,...proof}=row;
 return {...proof,originalRows:root.rows};
}
module.exports={priceAt,retuneZero};
if(require.main===module){
  if(process.argv.length!==3)throw Error("usage: node retune_roots.cjs <math-work>");
  const {rows,reader,checker}=loadEvidence(process.argv[2]);
  const num=path.resolve(process.argv[2],"research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/numerical");
  const {proposePrices}=require(path.join(num,"linear_prices.cjs"));
  const result=[];
  rows.forEach((r,i)=>{
    const q=retuneZero(r,reader,checker,proposePrices,[1n,4n,16n,256n,4096n]);
    if(q)result.push({i,...q});
  });
  console.log(JSON.stringify(result));
}
