// Research only. Exact Gaussian coordinates; all mixed pairs, no palette envelope.
function experiment(){
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sc=(k,[x,y])=>[k*x,k*y],sub=([x,y],[u,v])=>[x-u,y-v],norm=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],rot=([x,y])=>[-y,x],orb=z=>[z,rot(z),sc(-1n,z),sc(-1n,rot(z))],key=z=>z.join(","),abs=x=>x<0n?-x:x,cmp=(a,b)=>a<b?-1:a>b?1:0;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
const mx=a=>a.reduce((x,y)=>x>y?x:y,0n),prod=a=>a.reduce((x,y)=>x*y,1n),gm=a=>a.reduce(mul,[1n,0n]);
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
const out=[];
for(const ps0 of [[5,13,17,29,101,109,113,137],[5,13,17,65537,101,109,113,1000000009],[5,13,17,1009,101,109,113,10037]]){
const ps=ps0.map(BigInt),Q=prod(ps),gs=ps.map(p=>{for(let x=1n;x*x<p;x++){let y=BigInt(Math.floor(Math.sqrt(Number(p-x*x))));if(y>0n&&x*x+y*y===p)return [x,y]}throw Error("not split")});
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const ids=ps.map((_,i)=>i),selected=(c,t)=>ids.filter(i=>full(c,t,i)),exclusive=(c,t,s)=>selected(c,t).filter(i=>!full(1-c,s,i)),divides=(z,i,cc)=>mul(z,cc?gs[i]:conj(gs[i])).every(x=>x%ps[i]===0n);
const valid=(z,c,t,E)=>norm(z)>0n&&abs(z[0]+z[1])%2n===BigInt(c)&&4n*norm(z)<Q&&ids.every(i=>divides(z,i,false)===full(c,t,i)&&divides(z,i,true)===E.includes(i));
function pool(c,t,E){let g=gm([...selected(c,t).map(i=>gs[i]),...E.map(i=>conj(gs[i]))]),a=[];for(let x=-18;x<=18;x++)for(let y=-18;y<=18;y++){let z=mul(g,[BigInt(x),BigInt(y)]);if(z[0]>0n&&z[1]>=0n&&valid(z,c,t,E))a.push({z,E,r:norm(z)})}return a.sort((a,b)=>cmp(a.r,b.r)||key(a.z).localeCompare(key(b.z)))}
const strict=[0,1].map(c=>[0,1,2,3].map(t=>pool(c,t,[]))),erased=[0,1].map(c=>[0,1,2,3].map(t=>[0,1,2,3].map(s=>pool(c,t,exclusive(c,t,s)))));
function build(count,p,cap){
const A=[0,1].map(()=>[[],[],[],[]]),quota=[];
for(let t=0;t<4;t++){let s=p[t],aa=erased[0][t][s].filter(a=>a.r<=cap),bb=erased[1][s][t].filter(a=>a.r<=cap),q=Math.min(count,aa.length,bb.length);quota.push(q);A[0][t]=aa.slice(0,q).concat(strict[0][t].slice(0,count-q));A[1][s]=bb.slice(0,q).concat(strict[1][s].slice(0,count-q));}
if(A.flat().some(a=>a.length!==count)||A.flat(2).some(a=>a.r>cap))return null;
return {A,quota,p,erasedOrbits:2*quota.reduce((a,b)=>a+b,0),pairedOrbits:quota.reduce((a,b)=>a+b*b,0),rad:mx(A.flat(2).map(a=>a.r))};
}
function evaluate(A){
const pts=A.map(c=>c.flatMap((a,t)=>a.flatMap(o=>orb(o.z).map(z=>({z,t,E:o.E,r:o.r}))))),n=pts[0].length,K=new Set(),pins=pts.map(a=>a.map(()=>new Set())),pair=new Map();let G=0n,rad=mx(pts.flat().map(p=>p.r)),fullEdges=0,maxFullCloud=0,fullDouble=0;
if(pts[1].length!==n||new Set(pts.flat().map(a=>key(a.z))).size!==2*n)throw Error("sizes");
for(let c=0;c<2;c++)for(const a of pts[c])if(!valid(a.z,c,a.t,a.E))throw Error("type");
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=pts[0][i],b=pts[1][j],k=norm(sub(a.z,b.z));G=gcd(G,k);K.add(k);pins[0][i].add(k);pins[1][j].add(k);
for(const z of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[z])throw Error("coverage");
if(exclusive(0,a.t,b.t).every(i=>a.E.includes(i))&&exclusive(1,b.t,a.t).every(i=>b.E.includes(i))){fullEdges++;let id=a.t+","+b.t;if(!pair.has(id))pair.set(id,{A:new Set(),B:new Set(),K:new Set()});let r=pair.get(id);r.A.add(i);r.B.add(j);r.K.add(k);}
}
let details=[];
for(const [id,h] of pair){let [t,s]=id.split(",").map(Number),P=prod(exclusive(0,t,s).map(i=>ps[i])),L=prod(exclusive(1,s,t).map(i=>ps[i])),S=prod(selected(0,t).filter(i=>full(1,s,i)).map(i=>ps[i])),U=Q/(S*P*L);
let A1=[...h.A].map(i=>pts[0][i]),B1=[...h.B].map(i=>pts[1][i]),classes=(X,d,m)=>{let r=new Map();for(let a of X){if(a.r%d)throw Error("norm factor");let v=a.r/d,k=v%m;if(!r.has(k))r.set(k,{size:0,norms:new Set()});let c=r.get(k);c.size++;c.norms.add(v)}return r};
let aa=classes(A1,S*P*P,L),bb=classes(B1,S*L*L,P);
const ceil=(a,b)=>Math.floor((a+b-1)/b);let lower=0,seen=new Map(),pinMax=0,checks=0;
for(let a of aa.values())for(let b of bb.values())lower+=Math.max(ceil(a.size,2*a.norms.size),ceil(b.size,2*b.norms.size));
for(let c=0;c<2;c++){let X=c?B1:A1,Y=c?A1:B1,M=c?L:P,D=c?S*P*P:S*L*L;
for(let a of X){let m=new Map();for(let b of Y){let k=norm(sub(a.z,b.z));if(k%S)throw Error("shared norm");let v=b.r/D,res=v%M;let e=m.get(k)||{res,count:0,norms:new Map()};if(e.res!==res)throw Error("norm residue");e.count++;e.norms.set(v,(e.norms.get(v)||0)+1);m.set(k,e);checks++;}for(let e of m.values()){if([...e.norms.values()].some(x=>x>2))throw Error("circle intersection");if(e.count>2*e.norms.size)throw Error("fiber");pinMax=Math.max(pinMax,e.count);}
}}
if(h.K.size<lower)throw Error("lower");maxFullCloud=Math.max(maxFullCloud,Math.min(A1.length,B1.length));fullDouble+=A1.length*B1.length-h.K.size;
details.push({t,s,P,L,S,U,na:A1.length,nb:B1.length,K:h.K.size,lower,classesA:aa.size,classesB:bb.size,pinMax,checks});
}
return {n,K:K.size,G,rad,fullEdges,maxFullCloud,fullDouble,details,pinDeficit:2*n*n-pins.flat().reduce((a,b)=>a+b.size,0),minPin:Math.min(...pins.flat().map(p=>p.size))};
}
const cases=[];
for(const count of [2,4,8,16]){
let A=strict.map(c=>c.map(a=>a.slice(0,count)));if(A.flat().some(a=>a.length!==count))continue;let baseline=evaluate(A);
for(const cap of [baseline.rad,16n*baseline.rad,(Q-1n)/4n].map(x=>x<(Q-1n)/4n?x:(Q-1n)/4n)){
let options=perm([0,1,2,3]).map(p=>build(count,p,cap)).filter(Boolean).sort((a,b)=>b.pairedOrbits-a.pairedOrbits||cmp(a.rad,b.rad));
if(!options.length)continue;let best=options[0],final=evaluate(best.A);cases.push({count,cap,baseline,initial:A,final,A:best.A,p:best.p,quota:best.quota,optionCount:options.length,pairedOrbits:best.pairedOrbits});
}}
out.push({ps,gs,Q,poolSizes:erased.map(c=>c.map(t=>t.map(a=>a.length))),cases});
}
return out;
}

console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
