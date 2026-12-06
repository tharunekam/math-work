function auditAll(R,blocks,method){
 const Q=(x,y)=>x*x-x*y+y*y, rot=([x,y])=>[-y,x-y], trip=a=>[a,rot(a),rot(rot(a))], gcd=(a,b)=>b?gcd(b,a%b):a;
 const U=[],bound=Math.ceil(2*R/Math.sqrt(3));
 if(method===0){for(let x=1;x<=bound;x++)for(let y=0;y<x;y++)if(Q(x,y)<=R*R)U.push([x,y],[-x,-y]);}
 else {for(let x=-bound;x<=bound;x++)for(let y=-bound;y<=bound;y++){let a=Q(x,y);if(!a||a>R*R||trip([x,y]).some(([u,v])=>u<x||u===x&&v<y))continue;U.push([x,y]);}}
 const orbit=U.map(trip), norms=U.map(([x,y])=>Q(x,y)), d=(i,j)=>method===0?orbit[j].map(([x,y])=>Q(U[i][0]-x,U[i][1]-y)):[Q(U[i][0]-U[j][0],U[i][1]-U[j][1]),Q(U[i][0]+U[j][1],U[i][1]-U[j][0]+U[j][1]),Q(U[i][0]-U[j][1]+U[j][0],U[i][1]+U[j][0])];
 let adj=U.map(()=>[]), edges=0, checked=0, sharpPass=0, allHitBlocks=0, doubleOnlyBlocks=0;
 for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++){checked++;let a=norms[i],b=norms[j],sharp=blocks.every(B=>B.some(p=>(a*a+a*b+b*b)%p===0));if(sharp)sharpPass++;if(method===1&&!sharp)continue;
 let ds=d(i,j);if(!ds.every(t=>blocks.every(B=>B.some(p=>t%p===0))))continue;
 if(!sharp)throw Error("radial failure");edges++;adj[i].push(j);adj[j].push(i);
 for(let B of blocks)if(B.some(p=>ds.every(v=>v%p===0)))allHitBlocks++;else doubleOnlyBlocks++;
 }
 let rectangles=0,primitive=0,best=null,hist={};
 function take(i,j,k,l){rectangles++;let vals=[...d(i,k),...d(i,l),...d(j,k),...d(j,l)];if(vals.reduce(gcd,0)!==1)return;primitive++;let n=new Set(vals).size;hist[n]=(hist[n]||0)+1;if(!best||n<best.n)best={A:[U[i],U[j]],B:[U[k],U[l]],n,palette:[...new Set(vals)].sort((a,b)=>a-b)}}
 if(method===0){for(let i=0;i<U.length;i++)if(adj[i].length>=2){let next=new Map();for(let v of adj[i])for(let j of adj[v])if(j>i){let c=next.get(j)||[];c.push(v);next.set(j,c)}for(let [j,c] of next)for(let k=0;k<c.length;k++)for(let l=k+1;l<c.length;l++)if(i<c[k]&&i<c[l])take(i,j,c[k],c[l]);}}
 else {for(let i=0;i<U.length;i++)if(adj[i].length>=2)for(let j=i+1;j<U.length;j++)if(adj[j].length>=2){let c=adj[i].filter(v=>v>i&&adj[j].includes(v));for(let k=0;k<c.length;k++)for(let l=k+1;l<c.length;l++)take(i,j,c[k],c[l]);}}
 let triples=new Map();
 for(let v=0;v<U.length;v++){let a=adj[v];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++){let s=[a[i],a[j],a[k]].sort((x,y)=>x-y),key=s.join(","),c=triples.get(key)||[];c.push(v);triples.set(key,c)}}
 let rect3=0,prim3=0,hist3={},best3=null;
 for(let [key,c0] of triples){let a=key.split(",").map(Number),c=c0.filter(v=>v>a[0]);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)for(let k=j+1;k<c.length;k++){rect3++;let b=[c[i],c[j],c[k]],vals=a.flatMap(x=>b.flatMap(y=>d(x,y)));if(vals.reduce(gcd,0)!==1)continue;prim3++;let n=new Set(vals).size;hist3[n]=(hist3[n]||0)+1;if(!best3||n<best3.n)best3={A:a.map(x=>U[x]),B:b.map(y=>U[y]),n,palette:[...new Set(vals)].sort((a,b)=>a-b)} }}
 return {R,blocks,orbits:U.length,checked,sharpPass,edges,allHitBlocks,doubleOnlyBlocks,rectangles,primitive,hist,best,rect3,prim3,hist3,best3,maxDegree:Math.max(...adj.map(a=>a.length))};
}
function runAll(){
 const a=auditAll(45,[[7,13],[19,31]],0),b=auditAll(45,[[7,13],[19,31]],1);
 const invariant=x=>JSON.stringify(Object.fromEntries(Object.entries(x).filter(([k])=>k!=="best"&&k!=="best3")));
 if(invariant(a)!==invariant(b))throw Error("mismatch");
 const expand=U=>U.flatMap(([x,y])=>[[x,y],[-y,x-y],[y-x,-x]]);
 const A=expand(a.best.A),B=expand(a.best.B), hist={},gcd=(a,b)=>b?gcd(b,a%b):a;let g=0n;
 for(let [x,y] of A)for(let [u,v] of B){let s=BigInt(x)-BigInt(u),t=BigInt(y)-BigInt(v),d=s*s-s*t+t*t;g=gcd(g,d);if(![[7n,13n],[19n,31n]].every(ps=>ps.some(p=>d%p===0n)))throw Error("cover");hist[d]=(hist[d]||0)+1}
 if(g!==1n||JSON.stringify(Object.keys(hist).map(Number).sort((x,y)=>x-y))!==JSON.stringify(a.best.palette)||new Set([...A,...B].map(String)).size!==12)throw Error("invalid witness");
 return {direct:a,filtered:b,fullWitness:{A,B,hist,gcd:String(g)}};
}
console.log(JSON.stringify(runAll(),null,2));
