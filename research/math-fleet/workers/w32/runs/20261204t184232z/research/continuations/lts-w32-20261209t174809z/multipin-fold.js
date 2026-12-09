// Research only. node multipin-fold.js <distributed-triples.json>
const fs=require('fs');
function experiment(input){
const B=BigInt,ps=input.ps.map(B),gs=input.gs.map(z=>z.map(B)),g=input.g.map(B),P=B(input.P),L=B(input.L),M=B(input.M),Q=B(input.Q),ids=ps.map((_,i)=>i);
const add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sc=(k,[x,y])=>[k*x,k*y],N=([x,y])=>x*x+y*y,rot=([x,y])=>[-y,x],orb=z=>[z,rot(z),sc(-1n,z),sc(-1n,rot(z))],key=z=>z.join(","),abs=x=>x<0n?-x:x,mod=(a,b)=>(a%b+b)%b,cmp=(a,b)=>a<b?-1:a>b?1:0,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},max=a=>a.reduce((x,y)=>x>y?x:y,0n);
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1)),sel=(c,t)=>ids.filter(i=>full(c,t,i)),exc=(c,t,s)=>sel(c,t).filter(i=>!full(1-c,s,i)),div=(z,i,cc)=>mul(z,cc?gs[i]:[gs[i][0],-gs[i][1]]).every(x=>x%ps[i]===0n);
const valid=(z,c,t,E,R)=>N(z)>0n&&N(z)<=R&&mod(z[0]+z[1],2n)===B(c)&&ids.every(i=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===E.includes(i));
const canon=z=>orb(z).find(([x,y])=>x>0n&&y>=0n),rec=(z,c)=>({z:canon(z),E:exc(c,0,0),r:N(z)});
const inv=(a,m)=>{let t=0n,u=1n,r=m,s=mod(a,m);while(s){let q=r/s;[t,u]=[u,t-q*u];[r,s]=[s,r-q*s]}if(r!==1n)throw Error("inverse");return mod(t,m)};
function motif(c,t,y0,phase,dx,dy,R,count,spacing){
let own=c?L:P,other=c?P:L,E=[exc(0,0,0),exc(1,0,0)],x0=mod(-t*y0*inv(other,own),own);if(mod(x0,2n)!==B(c))x0-=own;
let shift=sc(M,[B(dx),B(dy)]),pts=[],pins=[];
let step=spacing*own;let j0=B(phase);
for(let j=-5;j<=5;j++){
let k=j0+B(j)*step,X=other*(x0+2n*other*k),Y=other*(y0+2n*t*k);
let zs=[[X,Y],[X,-Y]].map(z=>mul(g,add(z,shift)));
if(zs.some(z=>!valid(z,1-c,0,E[1-c],R)))continue;
let keys=new Set([...pts.flatMap(a=>a.zs),...zs].map(z=>key(canon(z))));if(keys.size!==pts.length*2+2)continue;
pts.push({k,zs});
}
if(pts.length<3)return null;
// consider contiguous subwindows of at most floor((count-1)/2) index pairs
let best=null;
for(let h=0;h<pts.length;h++)for(let l=3;l<=Math.min(pts.length-h,Math.floor((count-1)/2));l++){
let J=pts.slice(h,h+l),pp=[];
for(let i=0;i<J.length;i++)for(let j=i+1;j<J.length;j++){
let s=J[i].k+J[j].k;
if(pp.some(p=>p.s===s))continue;
let x=other*x0+t*y0+(other*other+t*t)*s;if(x%own||mod(x,2n)!==B(c))continue;
let pin=mul(g,add([x,0n],shift));if(!valid(pin,c,0,E[c],R))continue;
let groups=new Map();for(let z of J.flatMap(x=>x.zs)){let d=N(sub(pin,z));if(!groups.has(d))groups.set(d,[]);groups.get(d).push(z)}
let fibers=[...groups.entries()].filter(([d,a])=>a.length>=4);if(!fibers.length)continue;
pp.push({s,pin,fibers});
}
pp.sort((a,b)=>b.fibers.length-a.fibers.length||cmp(N(a.pin),N(b.pin)));
let keep=[],seen=new Set();
for(let p of pp){let k=key(canon(p.pin));if(!seen.has(k)){seen.add(k);keep.push(p)}if(keep.length>=Math.min(count-2,5))break;}
if(keep.length<2)continue;
let score=keep.reduce((s,p)=>s+p.fibers.length,0),rad=max([...J.flatMap(x=>x.zs),...keep.map(p=>p.pin)].map(N));
let result={c,t,y0,phase,dx,dy,spacing,step,x0,J:J.map(x=>x.k),pts:J.flatMap(x=>x.zs).map(z=>rec(z,1-c)),pins:keep,pinRecs:keep.map(a=>rec(a.pin,c)),score,rad};
if(!best||score>best.score||score===best.score&&rad<best.rad)best=result;
}
return best;
}
function evaluate(A,R){
let pts=A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orb(a.z).map(z=>({z,t,E:a.E}))))),n=pts[0].length;if(pts[1].length!==n||new Set(pts.flat().map(a=>key(a.z))).size!==2*n)throw Error("size");
let pal=new Set(),pair=Array.from({length:4},()=>Array.from({length:4},()=>new Set())),pins=pts.map(c=>c.map(()=>new Map())),gcdK=0n;
for(let c=0;c<2;c++)for(let a of pts[c])if(!valid(a.z,c,a.t,a.E,R))throw Error("type");
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=pts[0][i],b=pts[1][j],k=N(sub(a.z,b.z));pal.add(k);pair[a.t][b.t].add(k);gcdK=gcd(gcdK,k);for(let [c,h] of [[0,i],[1,j]]){let m=pins[c][h];m.set(k,(m.get(k)||0)+1)}for(let h of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[h])throw Error("coverage")}
let fs=pins.map(c=>c.map(m=>[...m.values()].filter(x=>x>=4).length));return {n,K:pal.size,gcdK,rad:max(pts.flat().map(a=>N(a.z))),pair:pair.map(c=>c.map(s=>s.size)),minPin:Math.min(...pins.flat().map(m=>m.size)),maxFiber:Math.max(...pins.flat().map(m=>Math.max(...m.values()))),pinsWith4:fs.map(a=>a.filter(x=>x).length),pinsWith2Four:fs.map(a=>a.filter(x=>x>=2).length),fourFibers:fs.map(a=>a.reduce((s,x)=>s+x,0))};
}
const out=[];
for(let r of input.results){let count=r.count;if(count<8)continue;let baseline=r.baseline.map(c=>c.map(a=>a.map(z=>({...z,z:z.z.map(B),r:B(z.r)})))),R=B(r.baseStats.rad),baseStats=evaluate(baseline,R);let candidates=[[],[]],tested=0;
for(let c=0;c<2;c++)for(let spacing of [1n,2n])for(let t of [1n,2n,3n,4n,5n,6n,8n])for(let y0=1n;y0<=17n;y0+=2n)for(let phase of [0,1,-1])for(let dx of [0,20,-20])for(let dy of [0,20]){
tested++;let m=motif(c,t,y0,phase,dx,dy,R,count,spacing);if(m)candidates[c].push(m)
}
for(let c=0;c<2;c++)candidates[c].sort((a,b)=>b.score-a.score||b.pins.length-a.pins.length||cmp(a.rad,b.rad));
let best=null,trials=0;for(let a of candidates[0].slice(0,12))for(let b of candidates[1].slice(0,12)){
let G=[[],[]],W=[],keys=[new Set(),new Set()];
for(let m of [a,b]){let c=m.c;for(let p of m.pts){if(keys[1-c].has(key(p.z)))continue;G[1-c].push(p);keys[1-c].add(key(p.z))}for(let p of m.pinRecs){if(!keys[c].has(key(p.z))){G[c].push(p);keys[c].add(key(p.z))}}W.push({c,pins:m.pins,J:m.J,params:{t:m.t,y0:m.y0,x0:m.x0,phase:m.phase,step:m.step,dx:m.dx,dy:m.dy}});}
if(G.some(a=>a.length>count))continue;for(let c=0;c<2;c++)for(let p of baseline[c][0])if(G[c].length<count&&!keys[c].has(key(p.z))){G[c].push(p);keys[c].add(key(p.z))}
if(G.some(a=>a.length!==count))continue;let A=baseline.map((c,i)=>c.map((t,j)=>j===0?G[i]:t)),stats=evaluate(A,R);trials++;if(stats.gcdK!==1n)continue;let item={A,stats,W};if(!best||stats.K<best.stats.K)best=item;
}
out.push({count,R,baseline,baseStats,tested,candidates:candidates.map(a=>a.length),top:candidates.map(a=>a.slice(0,1)),trials,best});
}
return {ps,gs,g,P,L,M,Q,out};
}
console.log(JSON.stringify(experiment(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
