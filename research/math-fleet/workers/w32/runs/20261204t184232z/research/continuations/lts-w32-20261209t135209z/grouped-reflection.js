function experiment(){
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],sc=(k,[x,y])=>[k*x,k*y],norm=([x,y])=>x*x+y*y,dot=([x,y],[u,v])=>x*u+y*v,conj=([x,y])=>[x,-y],rot=([x,y])=>[-y,x],orb=z=>[z,rot(z),sc(-1n,z),sc(-1n,rot(z))],rep=z=>orb(z).find(([x,y])=>x>0n&&y>=0n),key=z=>z.join(","),abs=x=>x<0n?-x:x,cmp=(a,b)=>a<b?-1:a>b?1:0,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
function eg(a,b){if(b===0n)return [abs(a),a<0n?-1n:1n,0n];let [g,x,y]=eg(b,a%b);return [g,y,x-(a/b)*y]}
function nearest(a,b){return a>=0n?(a+b/2n)/b:-((-a+b/2n)/b)}
const max=x=>x.reduce((a,b)=>a>b?a:b,0n);
const all=[];
for(const block of [[5,13,17,29,101,109,113,137],[5,13,17,65537,101,109,113,1000000009]]){
const ps=block.map(BigInt),Q=ps.reduce((a,b)=>a*b,1n),gs=ps.map(p=>{for(let x=1n;x*x<p;x++){const y=BigInt(Math.floor(Math.sqrt(Number(p-x*x))));if(y>0n&&x*x+y*y===p)return [x,y]}throw Error("split")});
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const gen=(c,t)=>gs.reduce((g,z,i)=>full(c,t,i)?mul(g,z):g,[1n,0n]);
const divides=(z,i,cc)=>mul(z,cc?gs[i]:conj(gs[i])).every(x=>x%ps[i]===0n);
const valid=(z,c,t,erase=[])=>norm(z)>0n&&abs(z[0]+z[1])%2n===BigInt(c)&&4n*norm(z)<Q&&ps.every((_,i)=>divides(z,i,false)===full(c,t,i)&&divides(z,i,true)===erase.includes(i));
const groups=[],stats={candidates:0,valid:0,uniquePairs:0,groups:0,maxPairs:0,matchingChecks:0};
for(let pc=0;pc<2;pc++)for(let s=0;s<4;s++)for(let t=0;t<4;t++){
const tc=1-pc,g=gen(tc,t),E=ps.map((_,i)=>i).filter(i=>full(pc,s,i)&&!full(tc,t,i)),T=ps.map((_,i)=>i).filter(i=>!full(pc,s,i)&&full(tc,t,i));
const P=E.reduce((v,i)=>v*ps[i],1n),L=T.reduce((v,i)=>v*ps[i],1n),shared=gs.reduce((v,z,i)=>full(pc,s,i)&&full(tc,t,i)?mul(v,z):v,[1n,0n]);
for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){
const a0=mul(shared,[BigInt(x),BigInt(y)]),a=sc(P,a0);if(a[0]<=0n||a[1]<0n||!valid(a,pc,s,E))continue;
const w=mul([1n,-1n],a0),u=mul(conj(g),w),[h,j,k]=eg(...u);const pairs=new Map();
for(let m=1n;m<=3n;m++){
const D=m*L,d=sc(D,w),rhs=(P-D)*norm(a0);if(norm(d)>=Q||rhs%h)continue;
const z0=sc(rhs/h,[j,k]),step=[u[1]/h,-u[0]/h],shift=nearest(-dot(z0,step),norm(step));
for(let i=-16;i<=16;i++){
const z=add(z0,sc(shift+BigInt(i),step)),c=mul(g,z),b=add(c,d);stats.candidates++;
if(!valid(b,tc,t)||!valid(c,tc,t)||key(rep(b))===key(rep(c)))continue;
const B=rep(b),C=rep(c),ll=new Set(orb(B).map(z=>norm(sub(a,z)))),mm=new Set(orb(C).map(z=>norm(sub(a,z)))),labels=[...ll].filter(k=>mm.has(k));if(labels.length!==2)throw Error("double");stats.valid++;
const id=[key(B),key(C)].sort().join(";");pairs.set(id,{b:B,c:C,m,labels,R:max([norm(a),norm(B),norm(C)])});
}}
const list=[...pairs.values()].sort((b,c)=>cmp(b.R,c.R)),seen=new Set();for(const h of list){for(const z of [h.b,h.c]){if(seen.has(key(z)))throw Error("matching failure");seen.add(key(z));stats.matchingChecks++}}
if(list.length){groups.push({pc,s,t,E,a,a0,P,L,pairs:list});stats.uniquePairs+=list.length;stats.maxPairs=Math.max(stats.maxPairs,list.length)}
}}
stats.groups=groups.length;
const pools=[0,1].map(c=>[0,1,2,3].map(t=>{const g=gen(c,t),z=[];for(let x=-12;x<=12;x++)for(let y=-12;y<=12;y++){const a=mul(g,[BigInt(x),BigInt(y)]);if(a[0]>0n&&a[1]>=0n&&valid(a,c,t))z.push(a)}return z.sort((a,b)=>cmp(norm(a),norm(b))) }));
function evaluate(A){
const points=A.map(c=>c.flat().flatMap(orb)),n=points[0].length,labels=new Map(),pin=points.map(c=>c.map(()=>new Set()));let G=0n,rad=0n,over=[0,0,0,0,0],matches=0,maxDoubleDegree=0,maxDoubleAtPin=0,sameTypeDouble=0;
if(new Set(points.flat().map(key)).size!==2*n||points[1].length!==n)throw Error("disjoint");
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const z of A[c][t]){const E=ps.map((_,i)=>i).filter(i=>divides(z,i,true));if(!valid(z,c,t,E))throw Error("invalid");rad=max([rad,norm(z)])}
for(let i=0;i<n;i++)for(let j=0;j<n;j++){const v=norm(sub(points[0][i],points[1][j]));G=gcd(G,v);labels.set(v,(labels.get(v)||0)+1);pin[0][i].add(v);pin[1][j].add(v);const t=Math.floor(i/(n/4)),s=Math.floor(j/(n/4));if(v%ps[2*(t>>1)+(s>>1)]||v%ps[4+2*(t&1)+(s&1)])throw Error("shared")}
for(let c=0;c<2;c++)for(let s=0;s<4;s++)for(const a of A[c][s]){
let dd=0;
for(let t=0;t<4;t++){
const B=A[1-c][t],sets=B.map(b=>new Set(orb(b).map(z=>norm(sub(a,z))))),deg=B.map(()=>0);
const T=ps.map((_,i)=>i).filter(i=>!full(c,s,i)&&full(1-c,t,i)),strict=B.every(b=>T.every(i=>!divides(b,i,true)));
for(let i=0;i<B.length;i++)for(let j=0;j<i;j++){const k=[...sets[i]].filter(v=>sets[j].has(v)).length;if(k>=2){deg[i]++;deg[j]++;dd++;sameTypeDouble++}matches++}
if(strict){const md=Math.max(...deg);if(md>1)throw Error("strict matching");maxDoubleDegree=Math.max(maxDoubleDegree,md)}
}
const sets=A[1-c].flat().map(b=>new Set(orb(b).map(z=>norm(sub(a,z)))));for(let i=0;i<sets.length;i++)for(let j=0;j<i;j++)over[[...sets[i]].filter(k=>sets[j].has(k)).length]++;
maxDoubleAtPin=Math.max(maxDoubleAtPin,dd);
}
const sizes=pin.flat().map(s=>s.size);return {n,K:labels.size,gcd:G,rad,over,matches,maxDoubleDegree,maxDoubleAtPin,sameTypeDouble,pinDeficit:2*n*n-sizes.reduce((a,b)=>a+b,0),minPin:Math.min(...sizes),maxFiber:Math.max(...labels.values())};
}
const cases=[];
for(const count of [2,4,8,16]){
const initial=pools.map(c=>c.map(t=>t.slice(0,count))),baseline=evaluate(initial);
for(const capFactor of [100n,10000n,null]){
const cap=capFactor===null?(Q-1n)/4n:baseline.rad*capFactor;
const A=[0,1].map(()=>[0,1,2,3].map(()=>[])),chosen=[],has=(c,t,z)=>A[c][t].some(w=>key(w)===key(z));
const eligible=groups.map(g=>({...g,pairs:g.pairs.filter(h=>h.R<=cap)})).filter(g=>g.pairs.length);
eligible.sort((g,h)=>Math.min(count/2,h.pairs.length)-Math.min(count/2,g.pairs.length)||cmp(g.pairs[Math.min(count/2,g.pairs.length)-1].R,h.pairs[Math.min(count/2,h.pairs.length)-1].R));
for(const g of eligible){const {pc,s,t,a}=g,tc=1-pc;if(!has(pc,s,a)&&A[pc][s].length>=count)continue;
const selected=[];for(const h of g.pairs){const req=[h.b,h.c].filter(z=>!has(tc,t,z));if(req.length===0||A[tc][t].length+req.length>count)continue;A[tc][t].push(...req);selected.push(h)}
if(selected.length){if(!has(pc,s,a))A[pc][s].push(a);chosen.push({pc,s,t,a,P:g.P,L:g.L,pairs:selected})}}
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const z of pools[c][t]){if(A[c][t].length===count)break;if(!has(c,t,z))A[c][t].push(z)}
const final=evaluate(A);if(final.rad>cap)throw Error("cap");cases.push({count,capFactor,cap,baseline,final,chosen,A,initial});
}}
all.push({ps,gs,Q,stats,cases});
}
return all;
}
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
