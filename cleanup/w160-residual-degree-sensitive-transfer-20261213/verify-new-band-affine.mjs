import {readFileSync} from 'node:fs';
function solve(pair,graph,ids){
 const sum=a=>a.reduce((x,y)=>x+y,0n),ck=(b,m)=>{if(!b)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),p:a.split(",").map((x,i)=>BigInt(x)+BigInt(b.split(",")[i]))}));
 ck(rows.length===524&&rows.every(r=>r.p.length===16&&sum(r.p)===r.n),"rows");
 const adj=Array(16).fill(0);for(const [i,j] of graph.edges){adj[i]|=1<<j;adj[j]|=1<<i}
 function cop(M){for(let i=0;i<3;i++)if(M[i][i]<0n)return false;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(M[i][j]<0n&&M[i][j]**2n>M[i][i]*M[j][j])return false;for(let i=0;i<3;i++){let j=(i+1)%3,k=(i+2)%3;if(M[i][j]<0n&&M[i][k]<0n){let a=M[i][i],p=-M[i][j],q=-M[i][k],P=a*M[j][j]-p*p,Q=a*M[k][k]-q*q,T=p*q-a*M[j][k];return T<=0n||T*T<=P*Q}}return true}
 const cross=(a,b)=>sum(graph.edges.map(([i,j])=>a[i]*b[j]+a[j]*b[i]));
 const weights=[[1,0],[0,1]];for(let s=2;s<=10;s++)for(let a=1;a<s;a++)weights.push([a,s-a]);
 let ranked=0,exact=0,regions=0;
 function find(C,D){
  regions++;const cf=C.map(c=>c.map(x=>Number(x)/Number(D))),mid=Array.from({length:16},(_,i)=>(cf[0][i]+cf[1][i]+cf[2][i])/3),N=65536;
  const z=cf.map(()=>new Float64Array(N)),sz=new Float64Array(N),en=new Float64Array(N),cands=[];
  for(let mask=1;mask<N;mask++){let bit=mask&-mask,i=31-Math.clz32(bit),m=mask^bit;for(let j=0;j<3;j++)z[j][mask]=z[j][m]+cf[j][i];sz[mask]=sz[m]+mid[i];let e=0;for(let bits=m&adj[i];bits;bits&=bits-1)e+=mid[31-Math.clz32(bits&-bits)];en[mask]=en[m]+mid[i]*e}
  for(let mask=0;mask<N;mask++){if(z.some(t=>t[mask]>.500000000001))continue;for(let bits=(N-1)^mask;bits;bits&=bits-1){let i=31-Math.clz32(bits&-bits);if(cf.some((c,j)=>c[i]+z[j][mask]<.499999999999))continue;let e=0;for(let m=mask&adj[i];m;m&=m-1)e+=mid[31-Math.clz32(m&-m)];cands.push([en[mask]+(.5-sz[mask])*e,mask,i])}}
  ranked+=cands.length;cands.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
  for(const [_,mask,pivot] of cands.slice(0,128)){exact++;const H=C.map(c=>{let h=c.map((v,i)=>mask&(1<<i)?v:0n);h[pivot]=D/2n-sum(h);return h});if(H.some((h,j)=>h.some((v,i)=>v<0n||v>C[j][i])))continue;
   const O=H.map((h,j)=>h.map((v,i)=>C[j][i]-v)),M=H.map(a=>H.map(b=>D*D-25n*cross(a,b))),P=O.map(a=>O.map(b=>D*D-25n*cross(a,b)));
   for(const mode of weights){if(cop(M.map((rr,i)=>rr.map((v,j)=>BigInt(mode[0])*v+BigInt(mode[1])*P[i][j]))))return {mask,pivot,mode}}
  }return null;
 }
 function tree(C,D,d){const w=find(C,D);if(w)return w;if(d===2)return null;const [a,b,c]=C,tw=x=>x.map(v=>2n*v),plus=(x,y)=>x.map((v,i)=>v+y[i]),ab=plus(a,b),ac=plus(a,c),bc=plus(b,c);return [[tw(a),ab,ac],[ab,tw(b),bc],[ac,bc,tw(c)],[ab,bc,ac]].map(X=>tree(X,D*2n,d+1))}
 const complete=t=>t!==null&&(!Array.isArray(t)||t.every(complete));
 const result=ids.map(ids=>{const rr=ids.map(i=>rows[i]),D=2n*rr.reduce((x,y)=>x*y.n,1n),C=rr.map(v=>v.p.map(x=>x*(D/v.n))),t=tree(C,D,0);return {ids,tree:t,complete:complete(t)}});
 // Reconstruct each region in barycentric coordinates and audit with adjacency-matrix energies and bordered stationary determinants.
 const A=Array.from({length:16},()=>Array(16).fill(0n));for(const [i,j] of graph.edges){ck(i!==j&&A[i][j]===0n,"edge");A[i][j]=A[j][i]=1n}
 const bil=(a,b)=>sum(a.map((v,i)=>v*sum(b.map((w,j)=>A[i][j]*w))));
 const det=M=>M.length===0?1n:sum(M[0].map((x,j)=>(j%2?-1n:1n)*x*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))));
 let leaves=0,vertices=0,faces=0,stationary=0,internal=0,weighted=0;
 function audit(t,V,rr,d){if(Array.isArray(t)){ck(t.length===4&&d<2,"partition");internal++;const [a,b,c]=V,tw=x=>x.map(v=>2n*v),plus=(x,y)=>x.map((v,i)=>v+y[i]),ab=plus(a,b),ac=plus(a,c),bc=plus(b,c);const Q=[[tw(a),ab,ac],[ab,tw(b),bc],[ac,bc,tw(c)],[ab,bc,ac]];t.forEach((u,j)=>audit(u,Q[j],rr,d+1));return}
  ck(t&&t.pivot>=0&&t.pivot<16&&t.mask>=0&&t.mask<65536&&!(t.mask&(1<<t.pivot))&&t.mode.every(x=>Number.isSafeInteger(x)&&x>=0)&&t.mode.some(x=>x>0),"selector");
  const B=2n*rr.reduce((s,r)=>s*r.n,1n),D=B*2n**BigInt(d);
  const C=V.map(v=>Array.from({length:16},(_,i)=>sum(v.map((w,j)=>w*rr[j].p[i]*(B/rr[j].n)))));
  const H=C.map(c=>{const h=c.map((x,i)=>t.mask&(1<<i)?x:0n);h[t.pivot]=D/2n-sum(h);ck(sum(c)===D&&sum(h)*2n===D&&h.every((x,i)=>0n<=x&&x<=c[i]),"feasibility");vertices++;return h});
  const O=C.map((c,j)=>c.map((x,i)=>x-H[j][i])),M=H.map((h,i)=>H.map((g,j)=>BigInt(t.mode[0])*(D*D-25n*bil(h,g))+BigInt(t.mode[1])*(D*D-25n*bil(O[i],O[j]))));
  for(let s=1;s<8;s++){const I=[0,1,2].filter(i=>s&(1<<i)),K=I.map(i=>[...I.map(j=>M[i][j]),-1n]);K.push([...I.map(()=>1n),0n]);const z=det(K);faces++;if(!z)continue;const ns=K[0].map((_,j)=>det(K.map((r,i)=>r.map((x,k)=>k===j?(i===I.length?1n:0n):x))));if(ns.slice(0,-1).every(x=>x*z>0n)){stationary++;ck(ns.at(-1)*z>=0n,"negative stationary face")}}
  leaves++;if(t.mode.every(x=>x>0))weighted++;
 }
 for(const t of result)if(t.complete)audit(t.tree,[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]],t.ids.map(i=>rows[i]),0);
 const count=result.filter(x=>x.complete).length;ck(leaves===count+3*internal,"tree count");
 return {count,whole:result.filter(x=>x.complete&&!Array.isArray(x.tree)).length,regions,ranked,exact,leaves,internal,vertices,faces,stationary,weighted,result};
}
const [p,g,o]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(solve(p,JSON.parse(g),JSON.parse(o).undecided),null,2));
