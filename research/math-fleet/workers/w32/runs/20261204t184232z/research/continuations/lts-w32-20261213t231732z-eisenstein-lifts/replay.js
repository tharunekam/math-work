function replay(input){
const H=[[0n,0n],[2n,0n],[-2n,0n],[-1n,1n],[1n,-1n],[1n,1n],[-1n,-1n]];
const N=([u,v])=>(u*u+3n*v*v)/4n, minus=([u,v],[x,y])=>[u-x,v-y], plus=([u,v],[x,y])=>[u+x,v+y], mult=([u,v],[x,y])=>[(u*x-3n*v*y)/2n,(u*y+v*x)/2n], flip=([u,v])=>[u,-v], xodd=([u,v])=>(u+v)%4n!==0n;
const id=z=>z.join(":");
function root(p){const opts=[];for(let v=1;3*v*v<=4*p;v++){let m=4*p-3*v*v,u=Math.floor(Math.sqrt(m));if(u*u!==m)continue;for(let s of [...new Set([u,-u])]){let x=(s+v)/2;if(Number.isInteger(x)&&x>0)opts.push({x,v,s})}}opts.sort((a,b)=>a.x-b.x||a.v-b.v);if(!opts.length)throw Error("prime rep");return [BigInt(opts[0].s),BigInt(opts[0].v)]}
const local=new Map();for(let a of H)for(let b of H){let d=minus(a,b),k=id(d);if(!local.has(k))local.set(k,{d,edges:[]});local.get(k).edges.push([id(a),id(b)])}
let adjacency=H.map(a=>H.filter(b=>xodd(a)!==xodd(b)&&N(minus(a,b))===1n).length);
let deletionChecks=0;
for(let {d,edges} of local.values())if(xodd(d))for(let z of H){if(!edges.some(([a,b])=>a!==id(z)&&b!==id(z)))throw Error("deletion");deletionChecks++}
let energy=[...local.values()].reduce((a,b)=>a+b.edges.length**2,0);
let maxSupportTwo=0,fp=new Map();
for(let {d:a} of local.values())for(let {d:b} of local.values()){if(N(a)===0n||N(b)===0n)continue;let k=[N(a)+N(b),...mult(a,flip(b))].join(":");fp.set(k,1+(fp.get(k)||0))}
maxSupportTwo=Math.max(...fp.values());if(energy!==175||Math.min(...adjacency)<2||maxSupportTwo>12)throw Error("local check");
function control(n){let width=2*Math.ceil(Math.sqrt(2*n)/2),A=[],B=[];for(let y=0;A.length<n||B.length<n;y++)for(let x=0;x<width;x++){let c=x%2?B:A;if(c.length<n)c.push([x,y])}let s=new Set();for(let [a,b] of A)for(let [c,d] of B){let x=a-c,y=b-d;s.add(x*x-x*y+y*y)}return s.size}
const controls=Object.fromEntries([...new Set(input.cases.map(c=>c.n))].map(n=>[n,control(n)]));
let out=[];
for(let c of input.cases){const b=c.blocks.length;
let gs=c.blocks.map((ps,j)=>ps.reduce((g,p)=>mult(g,c.signs[j]?flip(root(p)):root(p)),[2n,0n]));
let ws=gs.map((g,j)=>{let w=[2n,0n];for(let k=0;k<b;k++)if(k!==j)w=mult(w,gs[k]);return c.mode==="equal"?mult(w,flip(g)):w});
let pts=[{z:[0n,0n],par:0}];for(let w of ws){let next=[];for(let t of pts)for(let d of H)next.push({z:plus(t.z,mult(w,d)),par:t.par^Number(xodd(d))});pts=next}
let A=pts.filter(x=>x.par===0).map(x=>x.z),B=pts.filter(x=>x.par===1).map(x=>x.z);
(A.length>B.length?A:B).pop();
if(new Set([...A,...B].map(id)).size!==2*c.n||A.length!==c.n||B.length!==c.n)throw Error("point set");
let S=new Set(),hitsA=A.map(()=>0),hitsB=B.map(()=>0),P=BigInt(c.P),rad=0n;
for(let z of [...A,...B])if(N(z)>rad)rad=N(z);
for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){let [u,v]=minus(A[i],B[j]);let L=(u*u+3n*v*v)/4n;S.add(L);if(L===P){hitsA[i]++;hitsB[j]++}}
let pin=c.mode==="equal"?[Math.min(...hitsA),Math.min(...hitsB)]:null;
if(S.size!==c.K||rad.toString()!==c.R2||JSON.stringify(pin)!==JSON.stringify(c.minPinAtP))throw Error("replay mismatch");
let g=0n;for(let L of S){let k=L;while(k){[g,k]=[k,g%k]}}if(g!==1n)throw Error("gcd");
let active=c.blocks.flat().filter(p=>{let q=BigInt(p);return [...S].some(x=>x%q===0n)&&[...S].some(x=>x%q!==0n)}).length;
if(active!==c.active)throw Error("active");
let hash=14695981039346656037n;for(let L of [...S].sort((a,b)=>a<b?-1:a>b?1:0)){for(let ch of L.toString()+"\n"){hash=BigInt.asUintN(64,(hash^BigInt(ch.charCodeAt(0)))*1099511628211n)}}
out.push({blocks:c.blocks,mode:c.mode,n:c.n,K:S.size,minPinAtP:pin,R2:rad.toString(),active,gcd:g.toString(),edges:A.length*B.length,sortedLabelFNV64:hash.toString(16).padStart(16,"0"),compactControl:controls[c.n]})}
return {local:{adjacency,deletionChecks,energy,maxSupportTwo},controls,cases:out,totalEdges:out.reduce((a,b)=>a+b.edges,0)}
}
const fs = require('node:fs');
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(require('node:path').join(__dirname,'results.json'),'utf8'))),null,2));
