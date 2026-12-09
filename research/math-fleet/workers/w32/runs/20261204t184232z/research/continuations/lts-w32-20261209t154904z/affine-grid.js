// Research-only. Usage: node affine-grid.js PATH_TO_GENERATION96_BILATERAL_ERASURE_JSON
const fs=require('fs');
function experiment(input){
const add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sc=(k,[x,y])=>[k*x,k*y],norm=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],rot=([x,y])=>[-y,x],orb=z=>[z,rot(z),sc(-1n,z),sc(-1n,rot(z))],key=z=>z.join(","),abs=x=>x<0n?-x:x,cmp=(a,b)=>a<b?-1:a>b?1:0;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}, egcd=(a,b)=>{if(!b)return [a,1n,0n];let [g,x,y]=egcd(b,a%b);return [g,y,x-a/b*y]},prod=a=>a.reduce((x,y)=>x*y,1n),gm=a=>a.reduce(mul,[1n,0n]),max=a=>a.reduce((x,y)=>x>y?x:y,0n);
let results=[];
for(const data of [input[1],input[2]]){
const ps=data.ps.map(BigInt),gs=data.gs.map(z=>z.map(BigInt)),Q=BigInt(data.Q),ids=ps.map((_,i)=>i);
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const sel=(c,t)=>ids.filter(i=>full(c,t,i)),exc=(c,t,s)=>sel(c,t).filter(i=>!full(1-c,s,i)),div=(z,i,cc)=>mul(z,cc?gs[i]:conj(gs[i])).every(x=>x%ps[i]===0n);
const valid=(z,c,t,E,cap)=>norm(z)>0n&&norm(z)<=cap&&abs(z[0]+z[1])%2n===BigInt(c)&&ids.every(i=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===E.includes(i));
const canonical=z=>orb(z).find(([x,y])=>x>0n&&y>=0n);
function evaluate(A,cap){
let pts=A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orb(a.z).map(z=>({z,t,E:a.E}))))),n=pts[0].length;
if(pts[1].length!==n||new Set(pts.flat().map(a=>key(a.z))).size!==2*n)throw Error("size/disjointness");
let K=new Set(),pair=Array.from({length:4},()=>Array.from({length:4},()=>new Set())),pins=pts.map(c=>c.map(()=>new Map())),gcdK=0n;
for(let c=0;c<2;c++)for(const a of pts[c])if(!valid(a.z,c,a.t,a.E,cap))throw Error("type");
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=pts[0][i],b=pts[1][j],k=norm(sub(a.z,b.z));K.add(k);pair[a.t][b.t].add(k);gcdK=gcd(gcdK,k);for(const [c,h] of [[0,i],[1,j]]){let m=pins[c][h];m.set(k,(m.get(k)||0)+1)}
for(const h of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[h])throw Error("coverage")}
let fibers=pins.map(c=>c.map(m=>Math.max(...m.values()))),deficit=pins.flat().reduce((s,m)=>s+n-m.size,0);
return {n,K:K.size,gcdK,rad:max(pts.flat().map(a=>norm(a.z))),pair:pair.map(c=>c.map(s=>s.size)),deficit,maxFiber:Math.max(...fibers.flat()),pinsWith3:fibers.flat().filter(x=>x>=3).length,pinsWith4:fibers.flat().filter(x=>x>=4).length,minPin:Math.min(...pins.flat().map(m=>m.size))};
}
function grid(t,s,count,cap,offset,stretch){
let E=[exc(0,t,s),exc(1,s,t)],P=prod(E[0].map(i=>ps[i])),L=prod(E[1].map(i=>ps[i])),g=gm(sel(0,t).filter(i=>full(1,s,i)).map(i=>gs[i])),[d,u,w]=egcd(P,L);if(d!==1n)throw Error("not coprime");
let v=-w;if(u%2n!==0n){u+=L;v+=P}
if(P*u-L*v!==1n||u%2n!==0n||abs(v)%2n!==1n)throw Error("bezout");
let step=2n*P*L,outs=[];
for(let c=0;c<2;c++){
let a0=(c?L*v:P*u)*BigInt(offset),pool=new Map();
for(let x=-8;x<=8;x++)for(let y=-8;y<=8;y++){
let z=canonical(mul(g,[a0+step*BigInt(x*stretch),step*BigInt(y)]));if(z&&valid(z,c,c?s:t,E[c],cap))pool.set(key(z),{z,E:E[c],r:norm(z)});
}
let a=[...pool.values()].sort((a,b)=>cmp(a.r,b.r)||key(a.z).localeCompare(key(b.z))).slice(0,count);
if(a.length<count)return null;outs.push(a)
}
return {outs,P,L,g,offset,stretch,step};
}
for(const c of data.cases.filter((c,i)=>i%3===0||i%3===2)){
let cap=BigInt(c.cap),A=c.A.map(c=>c.map(t=>t.map(a=>({z:a.z.map(BigInt),E:a.E,r:BigInt(a.r)})))),baseline=evaluate(A,cap),best=baseline,final=A,steps=[],trials=0;
for(let t=0;t<4;t++){
let s=c.p[t],candidate=null;
for(let offset of [1,3,7,11])for(let stretch of [1,2]){
let g=grid(t,s,c.count,cap,offset,stretch);if(!g)continue;
let copy=final.map(c=>c.slice());copy[0][t]=g.outs[0];copy[1][s]=g.outs[1];let z=evaluate(copy,cap);trials++;
if(z.gcdK!==1n)continue;
if(z.K<best.K&&(!candidate||z.K<candidate.z.K))candidate={copy,z,g,t,s}
}
if(candidate){final=candidate.copy;best=candidate.z;let {outs,...params}=candidate.g;steps.push({t,s,...params,K:best.K})}
}
results.push({ps:data.ps,gs:data.gs,Q,cap,count:c.count,baseline,initial:A,final:best,A:final,steps,trials})
}
}
return results;
}
console.log(JSON.stringify(experiment(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
