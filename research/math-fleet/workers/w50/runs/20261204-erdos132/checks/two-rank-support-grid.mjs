// Exact finite regression for the two-rank support and the frequent-long palette.
const sites=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]);
const ds=sites.map(([x,y])=>sites.map(([u,v])=>(x-u)**2+(y-v)**2));
function support(A,center,other,spokes,K) {
  const rings=new Map();
  for(const i of A){
    let r=ds[i][center];
    if(!spokes.has(r))continue;
    if(!rings.has(r))rings.set(r,[]);
    rings.get(r).push(i);
  }
  const ends=new Set();
  for(const row of rings.values()){
    row.sort((i,j)=>(sites[i][1]-sites[center][1])*(sites[j][0]-sites[center][0])-
                     (sites[i][0]-sites[center][0])*(sites[j][1]-sites[center][1]));
    for(const i of row.slice(0,K).concat(row.slice(-K)))ends.add(i);
  }return ends;
}
const c={configurations:0,shortSpectrum:0,supportedTwoRanks:0,selectedPairs:0,highRadiusPairs:0,diameterPairs:0};
for(let mask=1;mask<65536;mask++){
  const A=[];for(let i=0;i<16;i++)if(mask & 1<<i)A.push(i);
  const n=A.length;if(n<2)continue;
  const edge=[],freq=new Map();let diameter=0;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const d=ds[A[i]][A[j]];
    edge.push([A[i],A[j],d]);freq.set(d,(freq.get(d)||0)+1);diameter=Math.max(d,diameter);
  }
  const L=[...freq.keys()].sort((a,b)=>b-a),rare=L.filter(d=>freq.get(d)<=n),R=rare.length,K=R+2;
  c.configurations++;
  const diameters=edge.filter(e=>e[2]===diameter);c.diameterPairs+=diameters.length;
  if(L.length<K){c.shortSpectrum++;if(n>2+2*(R+1)**2)throw Error("short spectrum bound");continue;}
  c.supportedTwoRanks++;
  const above=L.slice(0,K).filter(d=>freq.get(d)>n);
  if(above.length<2)throw Error("two frequent values missing");
  for(const [a,b] of diameters){
    const H=L.filter(d=>4*d>diameter&&freq.get(d)>n&&A.some(i=>ds[i][a]===d||ds[i][b]===d));
    const T=new Set([...H,...rare,diameter/4]);
    if(n>4+8*(R+H.length+1)*(R+2)*(4*R+3))throw Error("final two-rank inequality");
    if(A.some(i=>!T.has(ds[i][a])&&!T.has(ds[i][b])))throw Error("uncovered site");
    const B=new Set([...support(A,a,b,T,K),...support(A,b,a,T,K)]);
    if(B.size>4*T.size*K)throw Error("support size");
    for(let i=0;i<above.length;i++)for(let j=0;j<i;j++){
      c.selectedPairs++;
      const e=above[i],f=above[j],selected=edge.filter(v=>v[2]===e||v[2]===f);
      const inside=selected.filter(([x,y])=>x!==a&&x!==b&&y!==a&&y!==b);
      if(selected.length-inside.length>n+6||inside.length<n-4)throw Error("frequent deletion");
      if(2*e>diameter&&2*f>diameter){c.highRadiusPairs++;if(inside.length<n)throw Error("upper half");}
      if(inside.some(([x,y])=>!B.has(x)||!B.has(y)))throw Error("endpoint missing");
      const BL=new Set(edge.filter(v=>B.has(v[0])&&B.has(v[1])).map(v=>v[2]));
      if([...BL].filter(d=>d>e).length>R+1||[...BL].filter(d=>d>f).length>R)throw Error("rank order");
      if(n>4+(8*R+6)*B.size)throw Error("two geometric rank costs");
    }
  }
}console.log(JSON.stringify(c,null,2));