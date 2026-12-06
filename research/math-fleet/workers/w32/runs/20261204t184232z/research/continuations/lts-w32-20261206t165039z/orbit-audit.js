function check(R,blocks,independent){
 const primes=blocks.flat(), Q=(x,y)=>x*x-x*y+y*y, gcd=(a,b)=>b?gcd(b,a%b):a;
 const trip=(x,y)=>[[x,y],[-y,x-y],[y-x,-x]];
 const U=[], bound=Math.ceil(2*R/Math.sqrt(3));
 const add=(x,y)=>{let a=Q(x,y);if(a&&a<=R*R&&primes.every(p=>a%p!==0))U.push([x,y,a]);};
 if(independent){for(let x=-bound;x<=bound;x++)for(let y=-bound;y<=bound;y++){if(trip(x,y).some(([u,v])=>u<x||u===x&&v<y))continue;add(x,y)}}
 else {for(let x=1;x<=bound;x++)for(let y=0;y<x;y++){add(x,y);add(-x,-y)}}
 let checked=0,oldPass=0,sharpPass=0,edges=0,primitive=0,counts={},win=null,adj=U.map(()=>[]);
 for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++){
  checked++;let [x,y,a]=U[i],[u,v,b]=U[j];
  let old=blocks.every(B=>B.some(p=>((a%p)**3-(b%p)**3)%p===0));
  let sharp=blocks.every(B=>B.some(p=>(a*a+a*b+b*b)%p===0));
  if(old)oldPass++;if(sharp)sharpPass++;
  if(!independent&&!sharp)continue;
  let d=independent?[Q(x-u,y-v),Q(x+v,y-u+v),Q(x-v+u,y+u)]:trip(u,v).map(([z,w])=>Q(x-z,y-w));
  if(!d.every(t=>blocks.every(B=>B.some(p=>t%p===0))))continue;
  if(!sharp||!old)throw Error("radial failure");
  edges++;adj[i].push(j);adj[j].push(i);
  if(d.reduce(gcd,0)===1){primitive++;let k=new Set(d).size;counts[k]=(counts[k]||0)+1;if(!win||k<win.k)win={a:[x,y],b:[u,v],k,distances:d}}
 }
 let four=0;
 if(independent){for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++)if(adj[i].length>=2&&adj[j].length>=2){let c=adj[i].filter(v=>adj[j].includes(v)).length;four+=c*(c-1)/2}if(four%2)throw Error("parity");four/=2;}
 else {for(let i=0;i<U.length;i++)if(adj[i].length>=2){let pairs=new Map();for(let v of adj[i])for(let j of adj[v])if(j>i){let c=pairs.get(j)||[];c.push(v);pairs.set(j,c)}for(let c of pairs.values())for(let t=0;t<c.length;t++)for(let u=t+1;u<c.length;u++)if(i<c[t]&&i<c[u])four++}}
 return {R,blocks,units:U.length,checked,oldPass,sharpPass,edges,primitive,counts,balancedTwoOrbitMasks:four,maxDegree:Math.max(...adj.map(a=>a.length)),win};
}
function runAudit(){
 let results=[];for(const blocks of [[[7,13],[19,31]],[[7,13],[31,37]]]){let a=check(105,blocks,false),b=check(105,blocks,true);let invariant=x=>JSON.stringify(Object.fromEntries(Object.entries(x).filter(([k])=>k!=="win")));if(invariant(a)!==invariant(b))throw Error("independent recount mismatch");results.push({filtered:a,direct:b})}
 // Explicit all 9 cross pairs, not just one pin; use independent BigInt norm.
 let A=[[50,0],[0,50],[-50,-50]],B=[[-83,0],[0,-83],[83,83]],hist={};
 for(let [x,y] of A)for(let [u,v] of B){let s=BigInt(x)-BigInt(u),t=BigInt(y)-BigInt(v),d=s*s-s*t+t*t;hist[d]=(hist[d]||0)+1;}
 if(hist[5239]!==6||hist[17689]!==3||Object.keys(hist).length!==2)throw Error("witness mismatch");
 return {results,witness:{A,B,hist},scope:"nonzero norm-unit C3 orbits, radius 105, two separated 2-prime blocks; not arbitrary masks"};
}
console.log(JSON.stringify(runAudit(),null,2));
