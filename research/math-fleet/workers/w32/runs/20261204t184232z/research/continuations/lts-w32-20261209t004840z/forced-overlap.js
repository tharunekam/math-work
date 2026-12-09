function forced(){
 const P=[[5,2,1],[13,3,2],[17,4,1],[101,10,1],[109,10,3],[113,8,7]],q=P.reduce((a,p)=>a*p[0],1),W=[0,3,5,6].flatMap(a=>[0,3,5,6].map(b=>a+8*b)),N=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return Math.abs(a)},mod=(x,p)=>((x%p)+p)%p,key=z=>z.join(","),dist=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 let results=[],pairs=0;
 for(const [R,h] of [[8,8],[12,16],[16,32]])for(const mode of ["cyclic","paired","two-block"]){
  let C=[[],[]],fullCount=[0,0],targets=[[],[]];
  for(let color=0;color<2;color++)for(let i=0;i<W.length;i++){
   let w=W[i],g=P.reduce((a,p,j)=>mul(a,[p[1],w>>j&1?-p[2]:p[2]]),[1,0]),target=mode==="cyclic"?(i+color)%3:mode==="paired"?Math.floor(i/4)%3:((i+color)%2)*3+(Math.floor(i/4)+i%4)%3;
   targets[color].push(target);let p=P[target][0],cand=[];
   for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++){let u=[x,y],nu=N(u);if(nu>R*R||mod(x+y,2)!==color)continue;let bad=P.filter(p=>nu%p[0]===0).length;if(bad>1)continue;let z=mul(g,u),full=z[0]%p===0&&z[1]%p===0;cand.push({u,z,nu,full,bad})}
   cand.sort((a,b)=>Number(b.full)-Number(a.full)||a.bad-b.bad||Math.abs(a.z[1])-Math.abs(b.z[1])||a.nu-b.nu||a.u[0]-b.u[0]||a.u[1]-b.u[1]);if(cand.length<h)throw Error("quota");let chosen=cand.slice(0,h);fullCount[color]+=chosen.filter(a=>a.full).length;C[color].push(chosen.map(a=>a.z));
  }
  let n=W.length*h;if(new Set(C.flat(2).map(key)).size!==2*n)throw Error("dup");
  let L=new Set(),G=0,rowOverlap=0,maxOverlap=0,erased=0,multiErased=0,minPin=n,maxNorm=0;
  for(let i=0;i<W.length;i++){let row=new Set(),sum=0;
   for(let j=0;j<W.length;j++){let mask=W[i]^W[j],e=P.reduce((a,p,t)=>mask>>t&1?a*p[0]:a,1),local=new Set();for(let x of C[0][i])for(let y of C[1][j]){let k=dist(x,y),ea=q/gcd(q,k);if(e%ea!==0||!P.slice(0,3).some(p=>k%p[0]===0)||!P.slice(3).some(p=>k%p[0]===0))throw Error("coverage");let lost=P.filter(p=>(e/ea)%p[0]===0).length;if(lost>2)throw Error("erasure");if(lost)erased++;if(lost===2)multiErased++;G=gcd(G,k);local.add(k);L.add(k);row.add(k)}sum+=local.size}
   rowOverlap+=sum-row.size;maxOverlap=Math.max(maxOverlap,sum-row.size);
  }
  for(let color=0;color<2;color++)for(let x of C[color].flat()){minPin=Math.min(minPin,new Set(C[1-color].flat().map(y=>dist(x,y))).size);maxNorm=Math.max(maxNorm,N(x))}
  pairs+=n*n;results.push({mode,R,h,n,K:L.size,gcd:G,fullCount,rowOverlap,maxOverlap,erased,multiErased,minPin,maxNorm,targets,coordinates:C})
 }
 return{q,words:W,pairs,results}
}
function verify(data){const q=BigInt(data.q),W=data.words,P=[5n,13n,17n,101n,109n,113n],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},N=([x,y])=>x*x+y*y;let pairs=0;for(let v of data.results){const [a,b]=v.coordinates.map(c=>c.map(g=>g.map(z=>z.map(BigInt))));let D=new Set(),g=0n,erased=0,overlap=0,maxOverlap=0,multi=0;
 for(let i=0;i<W.length;i++){let row=new Set(),sum=0;for(let j=0;j<W.length;j++){let e=P.reduce((x,p,k)=>(W[i]^W[j])&(1<<k)?x*p:x,1n),L=new Set();for(let x of a[i])for(let y of b[j]){let k=N(x)+N(y)-2n*(x[0]*y[0]+x[1]*y[1]),ee=q/gcd(q,k),lost=P.filter(p=>e/ee%p===0n).length;if(e%ee||lost>2||k<=0n)throw Error("label");if(lost)erased++;if(lost===2)multi++;g=gcd(g,k);L.add(k);D.add(k);row.add(k);pairs++}sum+=L.size}overlap+=sum-row.size;maxOverlap=Math.max(maxOverlap,sum-row.size)}
 if(D.size!==v.K||Number(g)!==v.gcd||erased!==v.erased||multi!==v.multiErased||overlap!==v.rowOverlap||maxOverlap!==v.maxOverlap)throw Error("replay");
 }return{pairs,scopes:data.results.length}}
const data=forced(); console.log(JSON.stringify(data,null,2)); console.error(verify(data));
