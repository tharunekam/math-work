// Research only; independent dot product and graph replay. node replay-phases.js <translated-phases.json>
const fs=require('fs');
function replay(input){
const b=BigInt,ps=input.ps.map(b),gs=input.gs.map(x=>x.map(b)),q=b(input.Q);
const sq=x=>x*x,nn=([x,y])=>sq(x)+sq(y),dot=([x,y],[u,v])=>x*u+y*v,dist=(x,y)=>nn(x)+nn(y)-2n*dot(x,y),key=x=>x.join(","),abs=x=>x<0n?-x:x,gcd=(x,y)=>{x=abs(x);y=abs(y);while(y!==0n){let r=x%y;x=y;y=r}return x};
const fail=(x,m)=>{if(!x)throw Error(m)};
const members=(z)=>{let [x,y]=z.map(b);return [[x,y],[-y,x],[-x,-y],[y,-x]]};
const tests={edges:0,coverage:0,typeChecks:0,witnesses:0,witnessEdges:0,graphCases:0,graphComponents:0,progressionCases:0};
let configs=[];
for(let r of input.out)for(let [name,x] of [["baseline",{A:r.baseline,stats:r.baseStats,phases:[]}],["single",r.best1],["double",r.best2]]){
 if(!x)continue;
 const P=x.A.map((c,ci)=>c.flatMap((cloud,t)=>cloud.flatMap(o=>members(o.z).map(z=>({z,t,E:o.E})))));
 const [A,B]=P,n=A.length;fail(n===B.length&&n===r.count*16,"balanced");fail(new Set(P.flat().map(o=>key(o.z))).size===2*n,"disjoint");
 let radius=0n;
 for(let c=0;c<2;c++)for(let o of P[c]){
 let [x,y]=o.z;fail(((x+y)%2n+2n)%2n===b(c),"parity");
 if(nn(o.z)>radius)radius=nn(o.z);
 for(let i=0;i<ps.length;i++){let [u,v]=gs[i],p=ps[i];
 let wanted=c===0?(i<4?Math.floor(i/2)===Math.floor(o.t/2):Math.floor((i-4)/2)===o.t%2):(i<4?i%2===Math.floor(o.t/2):i%2===o.t%2);
 let ordinary=(x*u+y*v)%p===0n&&(y*u-x*v)%p===0n;
 let conjugate=(x*u-y*v)%p===0n&&(y*u+x*v)%p===0n;
 fail(ordinary===wanted&&conjugate===o.E.includes(i),"status");tests.typeChecks++;
 }}
 fail(radius===b(x.stats.rad)&&radius<=b(r.R)&&4n*radius<q,"radius");
 const table=Array.from({length:4},()=>Array.from({length:4},()=>new Set())),pal=new Set(),rows=P.map(c=>c.map(()=>new Map()));let common=0n;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 let a=A[i],z=B[j],d=dist(a.z,z.z);fail(d>0n,"positive");
 common=gcd(common,d);pal.add(d);table[a.t][z.t].add(d);
 for(let [c,h] of [[0,i],[1,j]]){let m=rows[c][h];m.set(d,1+(m.get(d)||0))}
 for(let block of [0,1]){let ix=block===0?2*Math.floor(a.t/2)+Math.floor(z.t/2):4+2*(a.t%2)+z.t%2;fail(d%ps[ix]===0n,"block");tests.coverage++}tests.edges++;
 }
 fail(common===1n&&pal.size===x.stats.K,"complete palette");
 fail(JSON.stringify(table.map(a=>a.map(s=>s.size)))===JSON.stringify(x.stats.pair),"type palettes");
 let hist=rows.map(a=>a.map(m=>Array.from(m.values()).filter(v=>v>=4).length));
 let counts=hist.map(a=>a.filter(v=>v>0).length),fibers=hist.map(a=>a.reduce((s,v)=>s+v,0));
 fail(JSON.stringify(counts)===JSON.stringify(x.stats.pinsWith4)&&JSON.stringify(fibers)===JSON.stringify(x.stats.fourFibers),"fiber counts");
 fail(Math.min(...rows.flat().map(m=>m.size))===x.stats.minPin,"min pin");
 let mf=0;for(let row of rows.flat())for(let v of row.values())mf=Math.max(mf,v);fail(mf===x.stats.maxFiber,"max fiber");
 for(let phase of x.phases)for(let w of phase.witnesses){
 const pin=w.pin.map(b);let ci=P.findIndex(c=>c.some(o=>key(o.z)===key(pin)));fail(ci>=0,"pin present");
 for(let [label,zs] of w.fibers){let d=b(label);fail(new Set(zs.map(key)).size===4,"4 distinct");
 for(let z of zs){let v=z.map(b);fail(P[1-ci].some(o=>key(o.z)===key(v))&&dist(pin,v)===d,"actual witness");tests.witnessEdges++}tests.witnesses++;
 }}
 configs.push({name,n,K:pal.size,pair00:table[0][0].size,radius:String(radius),counts,fibers});
}
for(let mask=1;mask<512;mask++){
 let J=Array.from({length:9},(_,i)=>i).filter(i=>mask>>i&1),W=J[J.length-1]-J[0];
 for(let s=0;s<=16;s++)for(let u=s+1;u<=16;u++){
 const d=u-s,adj=new Map(J.map(j=>[j,[]]));let m=0;
 for(let j of J)for(let k of J)if(j<k&&(j+k===s||j+k===u)){adj.get(j).push(k);adj.get(k).push(j);m++}
 let seen=new Set(),parts=0;
 for(let j of J)if(!seen.has(j)){parts++;let stack=[j],size=0,deg=0;seen.add(j);while(stack.length){let v=stack.pop();size++;deg+=adj.get(v).length;fail(adj.get(v).length<=2,"degree");for(let w of adj.get(v))if(!seen.has(w)){seen.add(w);stack.push(w)}}fail(deg/2===size-1,"forest");fail(size<=2*(Math.floor(W/d)+1),"capacity");tests.graphComponents++}
 fail(m===J.length-parts&&m<=J.length-Math.ceil(J.length/(2*(Math.floor(W/d)+1))),"total edge bound");tests.graphCases++;
 }
 for(let d=1;d<=9;d++)for(let r=0;r<d;r++){
 let I=Array.from({length:17},(_,i)=>i).filter(s=>s%d===r);let m=0;for(let j of J)for(let k of J)if(j<k&&I.includes(j+k))m++;
 fail(2*m<=J.length*Math.min(I.length,Math.floor(W/d)+1),"progression budget");tests.progressionCases++;
 }
}
return {configs,tests};
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
