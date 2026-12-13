function experiment(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], norm=([a,b])=>a*a+b*b, gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const prod=xs=>xs.reduce(mul,[1n,0n]);
 const gs=[[3,2],[4,1],[5,2],[6,1],[5,4],[7,2],[6,5],[10,1],[10,3],[15,28],[22,23]].map(a=>a.map(BigInt));
 const cases=[];
 for(const is of [[0,1],[0,2],[1,2],[3,4],[3,5],[4,6],[0,1,2],[0,2,3],[1,3,4],[2,4,5],[3,5,6]])for(let mask=0;mask<(1<<(is.length-1));mask++)cases.push({r:1,groups:is.map(i=>[i]),mask});
 for(const is of [[3,4],[4,5],[5,6]])for(let mask=0;mask<2;mask++)cases.push({r:2,groups:is.map(i=>[i]),mask});
 for(let mask=0;mask<4;mask++)cases.push({r:1,groups:[[0,1],[7,8],[9,10]],mask});
 const cache=new Map();
 function words(r,k){const key=r+","+k;if(cache.has(key))return cache.get(key);
  const A=[],B=[],patterns=[],formal=new Map();let a=[];
  function rec(range,f){if(a.length===2*k){f(a.slice());return}for(let x=-range;x<=range;x++){a.push(x);rec(range,f);a.pop()}}
  const odd=d=>Math.abs(d.reduce((s,x)=>s+x,0))%2===1;
  rec(r,d=>{if(d.some(x=>x)) (odd(d)?B:A).push(d)});
  rec(2*r,d=>{if(!odd(d))return;let n=0, v=[];for(let j=0;j<k;j++){n+=d[2*j]**2+d[2*j+1]**2;for(let l=0;l<j;l++){v.push(d[2*l]*d[2*j]+d[2*l+1]*d[2*j+1],d[2*l+1]*d[2*j]-d[2*l]*d[2*j+1])}}const f=[n,...v].join(",");formal.set(d.join(","),f);patterns.push(d)});
  const out={A,B,patterns,formal,formalK:new Set(formal.values()).size};cache.set(key,out);return out;
 }
 const results=[];
 for(const {r,groups,mask} of cases){
  const k=groups.length, gammas=groups.map((g,j)=>{const z=prod(g.map(i=>gs[i]));return j>0&&(mask>>(j-1)&1)?conj(z):z});
  const P=gammas.reduce((s,z)=>s*norm(z),1n), ws=gammas.map((z,j)=>mul(prod(gammas.filter((_,l)=>l!==j)),conj(z)));
  const {A,B,patterns,formal,formalK}=words(r,k);
  const point=d=>{let x=0n,y=0n;for(let j=0;j<k;j++){const [a,b]=mul([BigInt(d[2*j]),BigInt(d[2*j+1])],ws[j]);x+=a;y+=b}return [x,y]};
  const aa=A.map(point),bb=B.map(point), n=A.length;
  if(n!==B.length||new Set([...aa,...bb].map(z=>z.join(","))).size!==2*n)throw Error("point collision");
  let radius=[...aa,...bb].reduce((s,z)=>norm(z)>s?norm(z):s,0n);
  const pa=new Set(),direct=new Set(), bsets=bb.map(()=>new Set()), bfsets=bb.map(()=>new Set()), bunit=bb.map(()=>0);
  let maxA=0,maxB=0,exceptionA=0,exceptionB=0,minUnit=Infinity,maxUnit=0,mergers=0;
  for(let i=0;i<n;i++){
   const aset=new Set(),afset=new Set();let unit=0;
   for(let j=0;j<n;j++){
    const L=norm([aa[i][0]-bb[j][0],aa[i][1]-bb[j][1]]), f=formal.get(A[i].map((x,t)=>x-B[j][t]).join(","));
    if(f===undefined||L===0n)throw Error("invalid edge");
    direct.add(L);aset.add(L);bsets[j].add(L);afset.add(f);bfsets[j].add(f);
    if(L===P){unit++;bunit[j]++}
   }
   if(aset.size<afset.size){exceptionA++;mergers+=afset.size-aset.size}
   maxA=Math.max(maxA,n-aset.size);minUnit=Math.min(minUnit,unit);maxUnit=Math.max(maxUnit,unit);
  }
  for(let j=0;j<n;j++){if(bsets[j].size<bfsets[j].size){exceptionB++;mergers+=bfsets[j].size-bsets[j].size}maxB=Math.max(maxB,n-bsets[j].size);minUnit=Math.min(minUnit,bunit[j]);maxUnit=Math.max(maxUnit,bunit[j])}
  for(const d of patterns)pa.add(norm(point(d)));
  if(pa.size!==direct.size||[...pa].some(x=>!direct.has(x)))throw Error("difference replay mismatch");
  let g=0n;for(const x of direct)g=gcd(g,x);
  if(g!==1n||radius>=P*P||minUnit<2*k-1)throw Error("construction condition");
  // A compact balanced checkerboard control: first n of each parity in a square grid.
  let side=Math.ceil(Math.sqrt(2*n+1)),ga=[],gb=[];
  for(let x=0;x<side;x++)for(let y=0;y<side;y++)((x+y)%2?gb:ga).push([x,y]);
  ga=ga.slice(0,n);gb=gb.slice(0,n);let grid=new Set();
  for(const [x,y] of ga)for(const [u,v] of gb)grid.add((x-u)**2+(y-v)**2);
  results.push({r,groups:groups.map(g=>g.map(i=>String(norm(gs[i])))),mask,n,P:String(P),radius2:String(radius),K:direct.size,formalK,gridK:grid.size,minUnit,maxUnit,exceptionA,exceptionB,pinnedMergerSum:mergers,edges:n*n,vectorPatterns:patterns.length});
 }
 return results;
}
console.log(JSON.stringify(experiment(), null, 2));
