function erasureExperiment(){
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],sc=(k,[x,y])=>[k*x,k*y],norm=([x,y])=>x*x+y*y,dot=([x,y],[u,v])=>x*u+y*v,conj=([x,y])=>[x,-y],rot=([x,y])=>[-y,x],orb=z=>[z,rot(z),sc(-1n,z),sc(-1n,rot(z))],rep=z=>orb(z).find(([x,y])=>x>0n&&y>=0n),key=z=>z.join(","),abs=x=>x<0n?-x:x,cmp=(a,b)=>a<b?-1:a>b?1:0,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
function eg(a,b){if(b===0n)return [abs(a),a<0n?-1n:1n,0n];let [g,x,y]=eg(b,a%b);return [g,y,x-(a/b)*y]}
function nearest(a,b){if(b<=0n)throw Error("den");return a>=0n?(a+b/2n)/b:-((-a+b/2n)/b)}
const all=[];
for(const block of [[5,13,17,29,101,109,113,137],[5,13,17,65537,101,109,113,1000000009]]){
const ps=block.map(BigInt),Q=ps.reduce((a,b)=>a*b,1n),gs=ps.map(p=>{for(let x=1n;x*x<p;x++){const y=BigInt(Math.floor(Math.sqrt(Number(p-x*x))));if(y>0n&&x*x+y*y===p)return [x,y]}throw Error("split")});
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const gen=(c,t)=>gs.reduce((g,z,i)=>full(c,t,i)?mul(g,z):g,[1n,0n]);
const divides=(z,i,cc)=>mul(z,cc?gs[i]:conj(gs[i])).every(x=>x%ps[i]===0n);
const valid=(z,c,t,erase=[])=>norm(z)>0n&&abs(z[0]+z[1])%2n===BigInt(c)&&4n*norm(z)<Q&&ps.every((_,i)=>divides(z,i,false)===full(c,t,i)&&divides(z,i,true)===erase.includes(i));
const hits=[],stats={a:0,diophantine:0,candidates:0,validPairs:0,actualDouble:0,actualTriple:0};
for(let pc=0;pc<2;pc++)for(let s=0;s<4;s++)for(let t=0;t<4;t++){
const tc=1-pc,g=gen(tc,t);
const E=ps.map((_,i)=>i).filter(i=>full(pc,s,i)&&!full(tc,t,i));
const T=ps.map((_,i)=>i).filter(i=>!full(pc,s,i)&&full(tc,t,i));
const P=E.reduce((v,i)=>v*ps[i],1n),L=T.reduce((v,i)=>v*ps[i],1n);
const shared=gs.reduce((v,z,i)=>full(pc,s,i)&&full(tc,t,i)?mul(v,z):v,[1n,0n]);
for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){
const a0=mul(shared,[BigInt(x),BigInt(y)]),a=sc(P,a0);if(a[0]<=0n||a[1]<0n||!valid(a,pc,s,E))continue;stats.a++;
const w=mul([1n,-1n],a0),d=sc(L,w);if(norm(d)>=Q)continue;
const u=mul(conj(g),w),rhs=(P-L)*norm(a0);
const [h,j,k]=eg(...u);if(rhs%h)continue;stats.diophantine++;
const z0=sc(rhs/h,[j,k]),step=[u[1]/h,-u[0]/h];
const shift=nearest(-dot(z0,step),norm(step));
for(let i=-24;i<=24;i++){
const z=add(z0,sc(shift+BigInt(i),step)),c=mul(g,z),b=add(c,d);stats.candidates++;
if(!valid(b,tc,t)||!valid(c,tc,t)||key(rep(b))===key(rep(c)))continue;stats.validPairs++;
const B=rep(b),C=rep(c),ll=new Set(orb(B).map(z=>norm(sub(a,z)))),mm=new Set(orb(C).map(z=>norm(sub(a,z)))),labels=[...ll].filter(k=>mm.has(k));
if(labels.length<2)continue;if(labels.length===2)stats.actualDouble++;if(labels.length===3)stats.actualTriple++;
hits.push({pc,s,t,E,a,a0,b:B,c:C,d,P,L,labels,maxN:[norm(a),norm(b),norm(c)].reduce((v,w)=>v>w?v:w)});
}
}
}
hits.sort((a,b)=>cmp(a.maxN,b.maxN));
const cases=[];
function evalMask(A){
const P=A.map(c=>c.flat().flatMap(orb)),n=P[0].length,labels=new Map(),pin=P.map(c=>c.map(()=>new Set()));let G=0n,rad=0n,over=[0,0,0,0,0],erased=0,sharedChecks=0;
if(new Set(P.flat().map(key)).size!==2*n)throw Error("disjoint");
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const z of A[c][t]){const E=ps.map((_,i)=>i).filter(i=>divides(z,i,true));if(!valid(z,c,t,E))throw Error("invalid");if(E.length)erased++;if(norm(z)>rad)rad=norm(z)}
for(let i=0;i<n;i++)for(let j=0;j<n;j++){const v=norm(sub(P[0][i],P[1][j]));G=gcd(G,v);labels.set(v,(labels.get(v)||0)+1);pin[0][i].add(v);pin[1][j].add(v);const t=Math.floor(i/(n/4)),s=Math.floor(j/(n/4));if(v%ps[2*(t>>1)+(s>>1)]||v%ps[4+2*(t&1)+(s&1)])throw Error("shared");sharedChecks++}
for(let c=0;c<2;c++)for(const a of A[c].flat()){
const sets=A[1-c].flat().map(b=>new Set(orb(b).map(z=>norm(sub(a,z)))));
for(let i=0;i<sets.length;i++)for(let j=0;j<i;j++)over[[...sets[i]].filter(k=>sets[j].has(k)).length]++;
}
const sizes=pin.flat().map(s=>s.size);return {n,K:labels.size,gcd:G,rad,over,erased,sharedChecks,pinDeficit:2*n*n-sizes.reduce((a,b)=>a+b,0),minPin:Math.min(...sizes),maxPin:Math.max(...sizes),maxFiber:Math.max(...labels.values())};
}
const pools=[0,1].map(c=>[0,1,2,3].map(t=>{const g=gen(c,t),z=[];for(let x=-12;x<=12;x++)for(let y=-12;y<=12;y++){const a=mul(g,[BigInt(x),BigInt(y)]);if(a[0]>0n&&a[1]>=0n&&valid(a,c,t))z.push(a)}return z.sort((a,b)=>cmp(norm(a),norm(b))) }));
for(const count of [2,4,8]){
const A=[0,1].map(()=>[0,1,2,3].map(()=>[])),initial=pools.map(c=>c.map(t=>t.slice(0,count))),chosen=[];
const has=(c,t,z)=>A[c][t].some(w=>key(w)===key(z));
for(const h of hits){const req=[[h.pc,h.s,h.a],[1-h.pc,h.t,h.b],[1-h.pc,h.t,h.c]].filter(([c,t,z])=>!has(c,t,z));if(!req.length||req.some(([c,t])=>A[c][t].length+req.filter(([u,v])=>c===u&&t===v).length>count))continue;for(const [c,t,z] of req)A[c][t].push(z);chosen.push(h)}
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const z of pools[c][t]){if(A[c][t].length===count)break;if(!has(c,t,z))A[c][t].push(z)}
cases.push({count,chosen,initial,A,baseline:evalMask(initial),final:evalMask(A)});
}
all.push({ps,gs,Q,stats,hitExamples:hits.slice(0,20),cases});
}
return all;
}
console.log(JSON.stringify(erasureExperiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
