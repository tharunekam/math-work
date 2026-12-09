// Research only. node translated-phases.js <multipin-fold.json>
const fs=require('fs');
function phases(input){
const B=BigInt,ps=input.ps.map(B),gs=input.gs.map(z=>z.map(B)),g=input.g.map(B),M=B(input.M),Q=B(input.Q),ids=ps.map((_,i)=>i);
const add=([x,y],[u,v])=>[x+u,y+v],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],N=([x,y])=>x*x+y*y,rot=([x,y])=>[-y,x],orb=z=>[z,rot(z),[-z[0],-z[1]],[z[1],-z[0]]],key=z=>z.join(","),abs=x=>x<0n?-x:x,mod=(a,b)=>(a%b+b)%b,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1)),exc=(c,t,s)=>ids.filter(i=>full(c,t,i)&&!full(1-c,s,i)),div=(z,i,cc)=>mul(z,cc?gs[i]:[gs[i][0],-gs[i][1]]).every(x=>x%ps[i]===0n);
const valid=(z,c,t,E,R)=>N(z)>0n&&N(z)<=R&&mod(z[0]+z[1],2n)===B(c)&&ids.every(i=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===E.includes(i));
const canon=z=>orb(z).find(([x,y])=>x>0n&&y>=0n),rec=(z,c)=>({z:canon(z),E:exc(c,0,0),r:N(z)});
function evaluate(A,R,check=false){
let pts=A.map(c=>c.flatMap((arr,t)=>arr.flatMap(a=>orb(a.z).map(z=>({z,t,E:a.E}))))),n=pts[0].length;if(pts[1].length!==n||new Set(pts.flat().map(a=>key(a.z))).size!==2*n)throw Error("size");
let pal=new Set(),pair=Array.from({length:4},()=>Array.from({length:4},()=>new Set())),pins=pts.map(c=>c.map(()=>new Map())),gcdK=0n,rad=0n;
for(let c=0;c<2;c++)for(let a of pts[c]){if(!valid(a.z,c,a.t,a.E,R))throw Error("type");let q=N(a.z);if(q>rad)rad=q;}
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=pts[0][i],b=pts[1][j],k=N([a.z[0]-b.z[0],a.z[1]-b.z[1]]);pal.add(k);pair[a.t][b.t].add(k);gcdK=gcd(gcdK,k);for(let [c,h] of [[0,i],[1,j]]){let m=pins[c][h];m.set(k,(m.get(k)||0)+1)}if(check)for(let h of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])if(k%ps[h])throw Error("coverage")}
let fs=pins.map(c=>c.map(m=>[...m.values()].filter(x=>x>=4).length));return {n,K:pal.size,gcdK,rad,pair:pair.map(c=>c.map(s=>s.size)),minPin:Math.min(...pins.flat().map(m=>m.size)),maxFiber:Math.max(...pins.flat().map(m=>Math.max(...m.values()))),pinsWith4:fs.map(a=>a.filter(x=>x).length),pinsWith2Four:fs.map(a=>a.filter(x=>x>=2).length),fourFibers:fs.map(a=>a.reduce((s,x)=>s+x,0))};
}
let out=[];
for(let r of input.out){if(!r.top.some(a=>a.length))continue;let count=r.count,R=B(r.R),baseline=r.baseline.map(c=>c.map(a=>a.map(z=>({...z,z:z.z.map(B),r:B(z.r)})))),baseStats=evaluate(baseline,R,true);
let motif=r.top.flat()[0],c=motif.c,raw=[[],[]];
let rawTargets=new Map();for(let p of motif.pins)for(let [,zs] of p.fibers)for(let z of zs)rawTargets.set(key(z),z.map(B));
raw[1-c]=[...rawTargets.values()];raw[c]=motif.pins.map(p=>p.pin.map(B));
let candidates=[];
for(let dx of [-80,-40,-20,-5,0,5,20,40,80])for(let dy of [-80,-40,-20,-5,0,5,20,40,80]){
let d=mul(g,[M*B(dx),M*B(dy)]),points=raw.map(a=>a.map(z=>add(z,d)));if(points.some((a,i)=>a.some(z=>!valid(z,i,0,exc(i,0,0),R))))continue;
let rs=points.map((a,i)=>a.map(z=>rec(z,i)));
if(rs.some(a=>new Set(a.map(z=>key(z.z))).size!==a.length))continue;
let witnesses=motif.pins.map(p=>({pin:add(p.pin.map(B),d),fibers:p.fibers.map(([label,zs])=>[label,zs.map(z=>add(z.map(B),d))])}));
candidates.push({dx,dy,points,rs,witnesses});
}
function pack(ms){
let G=[[],[]],keys=[new Set(),new Set()];for(let m of ms)for(let i=0;i<2;i++)for(let p of m.rs[i]){if(!keys[i].has(key(p.z))){keys[i].add(key(p.z));G[i].push(p)}}
let motifCounts=G.map(a=>a.length);if(G.some(a=>a.length>count))return null;
for(let i=0;i<2;i++)for(let p of baseline[i][0])if(G[i].length<count&&!keys[i].has(key(p.z))){G[i].push(p);keys[i].add(key(p.z))}
if(G.some(a=>a.length!==count))return null;let A=baseline.map((a,i)=>a.map((t,j)=>j===0?G[i]:t));let stats=evaluate(A,R);if(stats.gcdK!==1n)return null;return {A,stats,motifCounts,phases:ms.map(m=>({dx:m.dx,dy:m.dy,witnesses:m.witnesses}))};
}
let singles=[],best1=null,best2=null,trials=0;
for(let m of candidates){let r=pack([m]);if(!r)continue;trials++;singles.push({m,r});if(!best1||r.stats.K<best1.stats.K)best1=r;}
singles.sort((a,b)=>a.r.stats.K-b.r.stats.K);
let trials2=0;for(let i=0;i<Math.min(singles.length,20);i++)for(let j=i+1;j<Math.min(singles.length,20);j++){if(singles[i].m.dy===singles[j].m.dy)continue;let r=pack([singles[i].m,singles[j].m]);if(!r)continue;trials2++;if(!best2||r.stats.K<best2.stats.K)best2=r;}
for(let r of [best1,best2])if(r){let s=evaluate(r.A,R,true);if(s.K!==r.stats.K)throw Error("replay");}
out.push({count,R,baseline,baseStats,candidates:candidates.length,trials,trials2,best1,best2,rawCounts:raw.map(a=>a.length)});
}
return {ps,gs,g,M,Q,out}
}
console.log(JSON.stringify(phases(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
