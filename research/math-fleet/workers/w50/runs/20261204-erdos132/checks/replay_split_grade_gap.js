// Exact bounded Q(sqrt(-7)) replay; physical label = integer norm.
function replay(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const M=2**22;let root=0;for(let m=2;m<M;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
 const mod=x=>((x%M)+M)%M; const v=x=>{x=mod(x);assert(x!==0,"precision");let k=0;while(x%2===0){x/=2;k++}return k};
 let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const S={configs:0,normChecks:0,nearTerminalMatchChecks:0,unequalDepthChecks:0,gapConfigs:0,nearTerminalCertificates:0,gapCertificates:0,smallMaxConfigs:0,newOverPrior:0,totalCertificates:0,failures:0};
 function run(A){const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]);let amin=Infinity,bmin=Infinity,D=0;const edges=[],mult=new Map();
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,x=v(R[i][0]-R[j][0]),y=v(R[i][1]-R[j][1]);assert(x+y===v(d),"norm");amin=Math.min(amin,x);bmin=Math.min(bmin,y);D=Math.max(D,d);edges.push({i,j,d,x,y});mult.set(d,(mult.get(d)||0)+1);S.normChecks++}
  const adj=Array.from({length:n},()=>[]),levels=new Map(),labels=new Map();let K=0;
  for(const e of edges){e.x-=amin;e.y-=bmin;e.k=e.x+e.y;K=Math.max(K,e.k);adj[e.i].push([e.j,e]);adj[e.j].push([e.i,e]);if(!levels.has(e.k))levels.set(e.k,{max:0,types:new Set});const g=levels.get(e.k);g.max=Math.max(g.max,e.d);g.types.add(e.x);if(!labels.has(e.d))labels.set(e.d,{k:e.k,types:new Set});const t=labels.get(e.d);assert(t.k===e.k,"label");t.types.add(e.x)}
  assert(K>0&&levels.has(0),"normalization");const unit=levels.get(0).max;assert(mult.get(unit)<=n,"unit rare");
  const old=unit!==D||[...levels].some(([k,g])=>k>0&&g.types.size===1)||[...labels].some(([d,t])=>t.k===K&&t.types.size<=2);
  const gap=!([...levels.keys()].some(k=>k<K&&2*k>=K));if(gap)S.gapConfigs++;
  let near=false,gc=false;for(const star of adj){const seen=new Set,halves=new Set;for(const [j,e] of star){if(e.k+1>=K){const key=e.k+","+e.x;assert(!seen.has(key),"near-terminal matching");seen.add(key);S.nearTerminalMatchChecks++}if(gap&&e.k===K){const h=2*e.x<=K;assert(!halves.has(h),"gap degree");halves.add(h)}}
   for(let i=0;i<star.length;i++)for(let j=i+1;j<star.length;j++){const [b,e]=star[i],[c,f]=star[j];if(e.k!==f.k||e.x===f.x)continue;const k=v(R[b][0]-R[c][0])-amin+v(R[b][1]-R[c][1])-bmin;assert(k===e.k-Math.abs(e.x-f.x),"drop");S.unequalDepthChecks++}}
  for(const [d,t]of labels){if(t.k>0&&t.k+1>=K&&t.types.size<=2){assert(mult.get(d)<=n,"near-terminal rare");near=true}if(gap&&t.k===K){assert(mult.get(d)<=n,"gap rare");gc=true}}
  if(K<=2){S.smallMaxConfigs++;assert(near||gc,"small max")}
  if(near)S.nearTerminalCertificates++;if(gc)S.gapCertificates++;if(near||gc){S.totalCertificates++;assert([...mult.values()].filter(c=>c<=n).length>=2,"two rare");if(!old)S.newOverPrior++}S.configs++;
 }
 const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);
 for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
 for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}
 return S
}
console.log(JSON.stringify(replay(),null,2));
