// Research-only exact construction. Usage: node distributed-triples.js
function experiment(){
const add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sc=(k,[x,y])=>[k*x,k*y],N=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],rot=([x,y])=>[-y,x],orb=z=>[z,rot(z),sc(-1n,z),sc(-1n,rot(z))],key=z=>z.join(","),abs=x=>x<0n?-x:x,mod=(a,b)=>(a%b+b)%b,cmp=(a,b)=>a<b?-1:a>b?1:0;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},prod=a=>a.reduce((x,y)=>x*y,1n),gm=a=>a.reduce(mul,[1n,0n]),max=a=>a.reduce((x,y)=>x>y?x:y,0n);
const ps=[5n,13n,17n,786433n,101n,109n,113n,1000000009n],ids=ps.map((_,i)=>i),Q=prod(ps),cap=(Q-1n)/4n;
let gs=ps.map(p=>{for(let q=2n;q*q<=p;q++)if(p%q===0n)throw Error("prime");for(let x=1n;x*x<p;x++){let y=BigInt(Math.floor(Math.sqrt(Number(p-x*x))));if(y>0n&&x*x+y*y===p)return [x,y]}throw Error("split")});
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const sel=(c,t)=>ids.filter(i=>full(c,t,i)),exc=(c,t,s)=>sel(c,t).filter(i=>!full(1-c,s,i)),div=(z,i,cc)=>mul(z,cc?gs[i]:conj(gs[i])).every(x=>x%ps[i]===0n);
const valid=(z,c,t,E)=>N(z)>0n&&N(z)<=cap&&mod(z[0]+z[1],2n)===BigInt(c)&&ids.every(i=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===E.includes(i));
const canonical=z=>orb(z).find(([x,y])=>x>0n&&y>=0n);
const record=(z,E)=>({z:canonical(z),E,r:N(z)});
function pool(c,t,E){let g=gm([...sel(c,t).map(i=>gs[i]),...E.map(i=>conj(gs[i]))]),a=[];for(let x=-24;x<=24;x++)for(let y=-24;y<=24;y++){let z=mul(g,[BigInt(x),BigInt(y)]);if(z[0]>0n&&z[1]>=0n&&valid(z,c,t,E))a.push(record(z,E))}return a.sort((a,b)=>cmp(a.r,b.r)||key(a.z).localeCompare(key(b.z)))}
const E=[exc(0,0,0),exc(1,0,0)],P=prod(E[0].map(i=>ps[i])),L=prod(E[1].map(i=>ps[i])),g=gm(sel(0,0).filter(i=>full(1,0,i)).map(i=>gs[i])),S=N(g),m=P*L,M=2n*m;
let patterns=[];
for(let i=1300n;i<3600n;i++)for(let e=-1n;e<=1n;e++){
let j=M/i+e,x=[i,1n],y=[i*j-M,j],nx=N(x),ny=N(y),a=-nx*y[1]+ny*x[1],b=nx*y[0]-ny*x[0];if(a%2n||b%2n)continue;
let v=[a/2n,b/2n];if(mod(v[0]+v[1],2n)!==1n||gcd(N(v),m)!==1n||S*N(v)>cap/2n)continue;
let V=[v,add(v,sc(M,x)),add(v,sc(M,y))];if(!V.every(z=>N(z)===N(v)))throw Error("circle");patterns.push({x,y,V,r:S*N(v)})
}
patterns.sort((a,b)=>cmp(a.r,b.r));
function pinBase(c,V){
let own=c?L:P,other=c?P:L,v=V[0],p=[];
for(let j=0;j<2;j++){
let want=j===0?BigInt(c):0n, found=null;
for(let k=0n;k<2n*other;k++){let x=own*k;if(mod(x,2n)===want&&mod(x+v[j],other)===0n){found=x>M/2n?x-M:x;break}}
if(found===null)throw Error("CRT");p.push(found)}
return p;
}
function candidates(c,V){
let base=pinBase(c,V),result=[];
for(let i=-9;i<=9;i++)for(let j=-9;j<=9;j++){
let a=add(base,sc(M,[BigInt(i),BigInt(j)])),pin=mul(g,a),targets=V.map(v=>mul(g,add(a,v)));
if(!valid(pin,c,0,E[c])||targets.some(t=>!valid(t,1-c,0,E[1-c])))continue;
let p=record(pin,E[c]),T=targets.map(z=>record(z,E[1-c]));
if(new Set(T.map(t=>key(t.z))).size!==3)continue;
result.push({pin,p,targets,T,r:max([N(pin),...targets.map(N)])})
}
return result.sort((a,b)=>cmp(a.r,b.r))
}
function evaluate(A){
let pts=A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orb(a.z).map(z=>({z,t,E:a.E}))))),n=pts[0].length;
if(pts[1].length!==n||new Set(pts.flat().map(a=>key(a.z))).size!==2*n)throw Error("size/disjointness");
let K=new Set(),pair=Array.from({length:4},()=>Array.from({length:4},()=>new Set())),pins=pts.map(c=>c.map(()=>new Map())),gcdK=0n;
for(let c=0;c<2;c++)for(const a of pts[c])if(!valid(a.z,c,a.t,a.E))throw Error("type");
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=pts[0][i],b=pts[1][j],k=N(sub(a.z,b.z));K.add(k);pair[a.t][b.t].add(k);gcdK=gcd(gcdK,k);for(const [c,h] of [[0,i],[1,j]]){let m=pins[c][h];m.set(k,(m.get(k)||0)+1)}
for(const h of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[h])throw Error("coverage")}
let fibers=pins.map(c=>c.map(m=>Math.max(...m.values()))),deficit=pins.flat().reduce((s,m)=>s+n-m.size,0);
return {n,K:K.size,gcdK,rad:max(pts.flat().map(a=>N(a.z))),pair:pair.map(c=>c.map(s=>s.size)),deficit,maxFiber:Math.max(...fibers.flat()),pinsWith3:fibers.map(a=>a.filter(x=>x>=3).length),pinsWith4:fibers.map(a=>a.filter(x=>x>=4).length),minPin:Math.min(...pins.flat().map(m=>m.size))};
}
const erased=[0,1].map(c=>[0,1,2,3].map(t=>pool(c,t,exc(c,t,t))));
let results=[];
for(let count of [4,8,16]){
let baseline=erased.map(c=>c.map(t=>t.slice(0,count)));if(baseline.flat().some(t=>t.length!==count))throw Error("baseline capacity");
let baseStats=evaluate(baseline),best=null,tries=0,modeResults=[];
for(let mode of ["one-sided-distributed","bilateral-distributed"]){
let limits=mode==="one-sided-distributed"?[Math.floor(count/3),0]:[Math.floor(count/4),Math.floor(count/4)];
best=null;
for(let pat of patterns.slice(0,30)){
let C=[candidates(0,pat.V),candidates(1,pat.V)],G=[[],[]],W=[],keys=[new Set(),new Set()];let possible=true;
for(let c=0;c<2;c++){
let chosen=0;
for(let q of C[c]){
if(chosen>=limits[c])break;
if(keys[c].has(key(q.p.z))||q.T.some(t=>keys[1-c].has(key(t.z))))continue;
if(G[c].length+1>count||G[1-c].length+3>count)continue;
G[c].push(q.p);keys[c].add(key(q.p.z));G[1-c].push(...q.T);q.T.forEach(t=>keys[1-c].add(key(t.z)));W.push({c,pin:q.pin,targets:q.targets,label:pat.r});chosen++;
}
if(chosen!==limits[c]){possible=false;break}
}
if(!possible)continue;
for(let c=0;c<2;c++)for(let q of erased[c][0])if(G[c].length<count&&!keys[c].has(key(q.z))){G[c].push(q);keys[c].add(key(q.z))}
if(G.some(a=>a.length!==count))continue;
let A=baseline.map((a,c)=>a.map((t,i)=>i===0?G[c]:t)),stats=evaluate(A);tries++;
if(stats.gcdK!==1n)continue;
if(!best||stats.K<best.stats.K)best={A,stats,W,pat,limits};
}
if(best)modeResults.push({mode,...best});
}
results.push({count,baseline,baseStats,tries,modeResults});
}
return {ps,gs,Q,cap,P,L,g,S,M,patternCount:patterns.length,results};
}
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
