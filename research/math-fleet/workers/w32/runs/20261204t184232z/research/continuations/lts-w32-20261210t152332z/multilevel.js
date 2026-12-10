function run(deltas,levels,kind){
 const N=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],conj=([x,y])=>[x,-y],add=([x,y],[u,v])=>[x+u,y+v],pow=(x,n)=>{let z=[1n,0n];while(n--)z=mul(z,x);return z},gcd=(a,b)=>b?gcd(b,a%b):a;const assert=(x,m)=>{if(!x)throw Error(m)};
 const ps=deltas.map(N),pmin=Number(ps.reduce((x,y)=>x<y?x:y)),A=[];
 for(let x=0;x*x<pmin;x++)for(let y=-Math.ceil(Math.sqrt(pmin));y<=Math.ceil(Math.sqrt(pmin));y++)if((x>0||y>0)&&x*x+y*y<pmin&&(kind==="disk"||x*x+y*y<pmin/4))A.push([BigInt(x),BigInt(y)]);
 const words=[];function rec(v){if(v.length===levels.length){words.push(v);return}for(let j=0;j<=levels[v.length];j++)rec(v.concat(j))}rec([]);
 const factors=words.map(w=>w.reduce((z,j,i)=>mul(z,mul(pow(deltas[i],j),pow(conj(deltas[i]),levels[i]-j))),[1n,0n]));
 const C=factors.map(f=>A.map(a=>mul(f,a))),m=words.length,n0=A.length,n=m*n0,all=new Set(),buckets=new Map(),seen=new Set(C.flat().map(a=>a.join(",")));assert(seen.size===n&&C.flat().every(a=>!seen.has(a.map(x=>-x).join(","))),"disjoint");
 let G=0n,pairs=0,checks=0,maxFiber=0,minRow=n0,nonInjective=0;const base=new Set(A.flatMap(a=>A.map(b=>N(add(a,b))))),rowUnion=new Set();
 for(let i=0;i<m;i++)for(let j=0;j<m;j++){
  const gap=words[i].map((v,k)=>Math.abs(v-words[j][k])),key=gap.join(","),cross=gap.some(x=>x),bucket=buckets.get(key)||new Set();buckets.set(key,bucket);
  for(let u=0;u<n0;u++){const row=new Map();for(let v=0;v<n0;v++){const L=N(add(C[i][u],C[j][v]));assert(L>0n,"positive");pairs++;G=gcd(G,L);all.add(L);bucket.add(L);row.set(L,(row.get(L)||0)+1);if(i===0&&u===0)rowUnion.add(L);for(let k=0;k<ps.length;k++){let z=L,e=0;while(z%ps[k]===0n){z/=ps[k];e++}if(gap[k])assert(e===levels[k]-gap[k],"exact gap valuation");else assert(e>=levels[k],"same coordinate valuation");checks++}}
   if(cross){let f=Math.max(...row.values());maxFiber=Math.max(maxFiber,f);minRow=Math.min(minRow,row.size);if(f>1)nonInjective++;assert(f<=4,"uniform occupancy");if(kind==="small")assert(f===1,"strict radius injectivity")}}}
 assert([...buckets.values()].reduce((a,s)=>a+s.size,0)===all.size,"disjoint gap palettes");assert(all.size>=base.size+(m-1)*Math.ceil(n0/4),"lower bound");
 return {deltas,levels,kind,base:A,n0,m,n,K:all.size,K0:base.size,gapK:[...buckets].map(([gap,s])=>[gap,s.size]),fixedPinK:rowUnion.size,pairs,checks,maxFiber,minRow,nonInjective,G};
}
const config=()=>[[[[2n,1n]],[1]],[[[2n,1n]],[6]],[[[3n,2n]],[5]],[[[4n,1n]],[4]],[[[5n,2n]],[3]],[[[2n,1n],[3n,2n]],[2,3]],[[[3n,2n],[4n,1n]],[2,2]],[[[4n,1n],[5n,2n]],[2,2]],[[[5n,2n],[6n,1n]],[2,2]]];
const result=config().flatMap(([d,l])=>["disk","small"].map(k=>run(d,l,k)));
console.log(JSON.stringify(result,(_,v)=>typeof v==='bigint'?v.toString():v,2));
