const experiment = function dirtyExperiment(){
 const add=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], N=([a,b])=>a*a+b*b, key=z=>z.join(","), mod=(x,p)=>(x%p+p)%p, gcd=(a,b)=>b?gcd(b,a%b):a;
 function gp(p){for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return[BigInt(a),BigInt(b)]}throw Error("prime")}
 function prod(a){return a.reduce(mul,[1n,0n])}
 function cart(a){let z=[[0n,0n]];for(let b of a)z=z.flatMap(x=>b.map(y=>add(x,y)));return z}
 let seed=0x8fd9721;function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
 function run(blocks, targets, trials){
 let ps=blocks.flat(), gs=ps.map(gp), G=prod(gs), q=N(G), h=ps.map((_,i)=>prod(gs.filter((_,j)=>i!==j)));
 let slots=blocks.flatMap((b,j)=>b.map((p,k)=>({p,j,k})));
 let tg=targets.map(p=>({p:BigInt(p),g:gp(p)}));
 // r_j = 1 except final r = -(b-1). The exceptional final slot shifts r by 1.
 let pools=slots.map(({p,j,k},i)=>{
  let out=[];
  for(let x=-20;x<=20;x++)for(let y=-20;y<=20;y++){
   if(!x&&!y)continue;let c=[BigInt(x),BigInt(y)], [a,b]=gs[i];
   if(mod(c[0]*b-c[1]*a,BigInt(p))===0n)continue;
   let ok=tg.every(({p,g:[u,v]})=>{
    let rr=j===blocks.length-1?1-blocks.length+(k===blocks[j].length-1?1:0):1;
    let [s,t]=gs[i];
    return mod(c[0]*v+c[1]*u-BigInt(rr)*(s*v+t*u),p)===0n;
   });
   if(ok)out.push(c)
  }
  out.sort((x,y)=>N(x)<N(y)?-1:N(x)>N(y)?1:0);
  if(!out.length)throw Error("no coefficient");
  return out.slice(0,12)
 });
 function calc(cs,detail=false){
 let H=h.map((a,i)=>mul(a,cs[i])), off=0, groups=blocks.map(b=>{let z=H.slice(off,off+b.length);off+=b.length;return z}),A=cart(groups), profiles=cart(groups.map(z=>z.flatMap((a,i)=>z.slice(i).map(b=>add(a,b)))));
 let labels=new Set(profiles.map(z=>N(z).toString())), X=A.reduce((m,z)=>N(z)>m?N(z):m,0n);
 if(!detail)return {K:labels.size,X};
 const n=A.length, aset=new Set(A.map(key));if(aset.size!==n||A.some(([x,y])=>aset.has(key([-x,-y]))))throw Error("disjoint");
 const actual=new Set();let g=0n;
 for(const a of A)for(const b of A){let L=N(add(a,b));actual.add(L.toString());g=gcd(g,L)}
 if(actual.size!==labels.size||new Set(profiles.map(key)).size!==profiles.length)throw Error("count");
 let stats=tg.map(({p,g:[u,v]})=>{let omit=0,dirty=0;for(let z of profiles)if(mod(z[0]*v-z[1]*u,p)!==0n){omit++;if(N(z)%p===0n)dirty++}return {p,omit,dirty}});
 // Verify exact chosen-prime omission at every point, every edge represented by profile.
 let cnt=0,clean=0;for(let z of profiles){let L=N(z), ok=true;for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),[a,b]=gs[i], omitted=mod(z[0]*b-z[1]*a,p)!==0n;if(!omitted&&L%p!==0n)throw Error("div");if(omitted&&L%p===0n)ok=false;cnt++}if(ok)clean++}
 return {n,K:labels.size,V:profiles.length,X,q,gcd:g,stats,clean,checks:cnt,orderedPairs:n*n,coefficients:cs,points:A}
 }
 let control=calc(ps.map((_,i)=>i===0?[2n,0n]:[1n,0n]),true);
 let first=calc(pools.map(z=>z[0]),true),best=first.gcd===1n?first:null;
 for(let t=0;t<trials;t++){let c=pools.map(z=>z[random(z.length)]),v=calc(c);if(best&&v.K>best.K)continue;let d=calc(c,true);if(d.gcd===1n&&(!best||d.K<best.K||d.K===best.K&&d.X<best.X))best=d}
 return {blocks,targets,trials,control,first,best,poolSizes:pools.map(z=>z.length)}
 }
 return [run([[5,13,17],[29,37,41]],[5,13],240),run([[5,13,17],[29,37,41],[73,89,97]],[5,13],300),run([[5,13,17,29],[37,41,53,61],[73,89,97,101]],[5,13],240),run([[5,13,17],[29,37,41],[73,89,97],[137,149,157]],[5,13],120)]
};
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
