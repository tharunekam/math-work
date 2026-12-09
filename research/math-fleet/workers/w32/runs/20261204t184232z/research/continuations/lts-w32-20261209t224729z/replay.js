const fs=require('fs');
function replay(data){
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 let results=[];
 for(let c of data)for(let mode of ["original","A"]){
 let A=c[mode].map(z=>z.map(BigInt)),ps=c.lo.concat(c.hi).map(BigInt),k=c.k,n=c.n;
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const norm=([x,y])=>x*x+y*y;
 const omission=i=>[Math.floor(Math.floor(i/c.quota)/k),k+Math.floor(i/c.quota)%k];
 const pointKeys=new Set(A.map(a=>a.join(",")));assert(pointKeys.size===n,"card");
 assert(A.every(a=>(a[0]>0n||a[0]===0n&&a[1]>0n)&&!pointKeys.has(a.map(x=>-x).join(","))),"disjoint");
 const cap=BigInt(c.cap),q=BigInt(c.q);assert(cap<q*q,"subperiod");assert(A.every(a=>norm(a)<=cap),"radius");
 let gs=ps.map(p=>{for(let x=1n;x*x<p;x++)for(let y=1n;x*x+y*y<=p;y++)if(x*x+y*y===p)return[x,y];throw Error("not split")});
 // Check exact point slot via roots of -1, rather than Gaussian division.
 let root=gs.map(([x,y],i)=>{let p=ps[i];for(let t=0n;t<p;t++)if((x+t*y)%p===0n)return t;throw Error("root")});
 const zero=(a,i)=>(a[0]+root[i]*a[1])%ps[i]===0n;
 for(let i=0;i<n;i++)for(let j=0;j<ps.length;j++)assert(zero(A[i],j)===!omission(i).includes(j),"exact type");
 let D=new Map(),cleanD=new Map(),local=new Map(),g=0n,cleanEdges=0,shared=0,cleanLocal=0,cleanSame=0,cleanRect=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 let a=A[i],b=A[j],z=norm(a)+norm(b)+2n*(a[0]*b[0]+a[1]*b[1]);assert(z>0n,"positive");g=gcd(g,z);D.set(z,(D.get(z)||0)+1);
 let missing=new Set([...omission(i),...omission(j)]);for(let l=0;l<2*k;l++)if(!missing.has(l)){assert(z%ps[l]===0n,"cover");shared++}
 if(ps.every((p,l)=>(z%p!==0n)===missing.has(l))){
 cleanEdges++;
 let u=Math.floor(i/c.quota),v=Math.floor(j/c.quota),t=[Math.min(u,v),Math.max(u,v)].join(":");
 let L=local.get(t)||new Set();L.add(z);local.set(t,L);
 let C=cleanD.get(z)||new Set();C.add(t);cleanD.set(z,C);
 }
 }
 for(let [z,ts] of cleanD){let r=ps.slice(0,k).filter(p=>z%p!==0n).length,s=ps.slice(k).filter(p=>z%p!==0n).length;assert(ts.size<=Math.max(1,Math.min(r,s)),"clean type pair capacity");}
 for(let [t,L] of local){let [u,v]=t.split(":").map(Number);if(Math.floor(u/k)===Math.floor(v/k)||u%k===v%k)cleanSame+=L.size;else cleanRect+=L.size;cleanLocal+=L.size}
 assert(cleanD.size>=cleanSame+Math.ceil(cleanRect/2),"clean bound");
 assert(g===1n&&D.size===c[mode==="A"?"best":"control"].K,"replay");
 results.push({k,quota:c.quota,n,mode,K:D.size,cleanEdges,cleanLabels:cleanD.size,cleanLocal,cleanSame,cleanRect,cleanBound:cleanSame+Math.ceil(cleanRect/2),dirtyOnlyLabels:D.size-cleanD.size,sharedChecks:shared,maxMultiplicity:Math.max(...D.values()),pairs:n*n})
 }return results
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+'/growing-mask.json','utf8'))),null,2));
