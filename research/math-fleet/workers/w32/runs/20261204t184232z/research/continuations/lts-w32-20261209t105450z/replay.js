function replay(packets){
let pairs=0,local=0,points=0,orbitChecks=0,totalTrials=0,totalAccepted=0,results=[];
for(const [file,packet] of packets)for(const r of packet.results){
 const n=r.n,Q=r.quota,ps=r.ps.map(BigInt),gens=r.gens.map(z=>z.map(BigInt)),q=ps.reduce((a,b)=>a*b,1n);
 const sets=[r.A,r.B].map(a=>a.map(z=>z.map(BigInt))),all=sets.flat(),key=z=>z.map(String).join(","),norm=z=>z[0]**2n+z[1]**2n,gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};
 const maxN=all.reduce((a,z)=>norm(z)>a?norm(z):a,0n);
 if(sets.some(a=>a.length!==n)||new Set(all.map(key)).size!==2*n||4n*maxN>=q||maxN>BigInt(r.cap))throw Error("size/radius");
 for(let c=0;c<2;c++)for(let i=0;i<n;i++){
  const [x,y]=sets[c][i],t=Math.floor(i/Q),row=Math.floor(t/2),col=t%2;
  if(((x+y)%2n+2n)%2n!==BigInt(c))throw Error("parity");
  for(let l=0;l<8;l++){
   const [u,v]=gens[l],p=ps[l];
   if(u*u+v*v!==p)throw Error("generator");
   const coord=l%4,full=(c===0?Math.floor(coord/2):coord%2)===(l<4?row:col);
   const divides=(x*u+y*v)%p===0n&&(y*u-x*v)%p===0n;
   if(divides!==full)throw Error("full");
   local++;
  }
  if(file.includes("orbits")){const mate=[-y,x];if(!sets[c].slice(t*Q,(t+1)*Q).some(z=>key(z)===key(mate)))throw Error("orbit");orbitChecks++}
  points++;
 }
 let hist=new Map(),byType=new Map(),pins=sets.map(a=>a.map(()=>new Set())),g=0n;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  const a=sets[0][i],b=sets[1][j],k=norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);
  if(k<=0n)throw Error("distance");
  const I=Math.floor(i/Q),J=Math.floor(j/Q),s=2*Math.floor(I/2)+Math.floor(J/2),t=4+2*(I%2)+J%2;
  if(k%ps[s]||k%ps[t])throw Error("shared");
  g=gcd(g,k);pins[0][i].add(k);pins[1][j].add(k);hist.set(k,(hist.get(k)||0)+1);
  const ty=I*4+J;if(!byType.has(k))byType.set(k,new Set());byType.get(k).add(ty);
  pairs++;
 }
 const sizes=pins.flat().map(s=>s.size);
 const actual={K:hist.size,gcd:Number(g),shared:n*n,maxN:Number(maxN),minPin:Math.min(...sizes),maxPin:Math.max(...sizes),pinnedDeficit:2*n*n-sizes.reduce((a,b)=>a+b,0),maxFiber:Math.max(...hist.values()),crossLabels:[...byType.values()].filter(s=>s.size>1).length,crossDeficit:[...byType.values()].reduce((a,s)=>a+s.size-1,0)};
 for(const [k,v] of Object.entries(actual))if(v!==r.final[k])throw Error(`${file} ${r.n} ${r.mode} ${k} ${v} != ${r.final[k]}`);
 if(g!==1n)throw Error("nonprimitive");
 totalTrials+=r.trials;totalAccepted+=r.accepted;results.push({file,n,mode:r.mode,large:r.ps[4],...actual,trials:r.trials,accepted:r.accepted});
}
return {cases:results.length,pairs,points,local,orbitChecks,totalTrials,totalAccepted,results};
}
const fs=require('fs');console.log(JSON.stringify(replay(process.argv.slice(2).map(p=>[p,JSON.parse(fs.readFileSync(p,'utf8'))])),null,2));
