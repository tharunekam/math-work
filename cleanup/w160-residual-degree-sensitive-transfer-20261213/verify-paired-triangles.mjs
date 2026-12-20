// Exact complementary affine pair census; source inputs pinned in PAIRED-TRIANGLES.md.
import {readFileSync} from 'node:fs';
function census(pair,sel,origins,graph){
 const N=524,H=3*N,sum=a=>a.reduce((s,x)=>s+x,0n),assert=(x,m)=>{if(!x)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),v:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 const singles=[...sel.matchAll(/⟨(\d+), #\[([0-9, ]+)\]⟩/g)].map(([_,n,a])=>({n:BigInt(n),v:a.split(",").map(x=>BigInt(x.trim()))}));
 assert(rows.length===N&&singles.length===485&&origins.length===N&&graph.edges.length===41,"shape");
 const hs=[],ps=[];
 for(let i=0;i<N;i++){
  const {n,v}=rows[i],o=origins[i],t=singles[97*o[1]+o[2]];
  assert(t&&t.n>0n&&t.v.length===16,"single");
  let m=0;
  for(let j=0;j<16;j++){const w=v[0][j]+v[1][j];assert(w*t.n>=t.v[j]*n,"capacity "+i);if(w>0n)m|=1<<j}
  assert(m===o[0],"origin mask");
  for(const h of [{n,v:v[0]},{n,v:v[1]},t]){
   assert(h.n>0n&&h.v.length===16&&h.v.every(x=>x>=0n)&&2n*sum(h.v)===h.n,"mass");
   const d=Array(16).fill(0n);for(const [a,b] of graph.edges){d[a]+=h.v[b];d[b]+=h.v[a]}
   hs.push({...h,d,u:h.n*h.n-25n*sum(h.v.map((x,j)=>x*d[j]))});
  }
  assert(hs[3*i+2].u>=0n,"single slack");
  ps.push(hs[3*i].u+hs[3*i+1].u);
  assert(ps[i]>=0n,"paired slack");
 }
 const dot=(a,b)=>sum(a.d.map((v,k)=>v*b.v[k]));
 const c=Array(H*H),ok=new Uint8Array(H*H),pos=new Uint8Array(H*H);
 for(let i=0;i<H;i++)for(let j=i+1;j<H;j++){
  const x=hs[i],y=hs[j];if(x.u<0n||y.u<0n)continue;
  const z=25n*dot(x,y)-x.n*y.n;if(z>0n&&z*z>x.u*y.u)continue;
  ok[i*H+j]=ok[j*H+i]=1;
  if(z>0n)pos[i*H+j]=pos[j*H+i]=1;
  c[i*H+j]=c[j*H+i]=z;
 }
 const pc=[Array(N*N),Array(N*N)],pok=new Uint8Array(N*N);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
  const a=hs[3*i],b=hs[3*i+1],d=hs[3*j],e=hs[3*j+1];
  for(let t=0;t<2;t++){
   const z=25n*(t?dot(a,e)+dot(b,d):dot(a,d)+dot(b,e))-2n*a.n*d.n;
   pc[t][i*N+j]=z;
   if(z<=0n||z*z<=ps[i]*ps[j])pok[i*N+j]|=1<<t;
  }
 }
 function cp(a,b,d,p,q,r){
  if((p>0n?1:0)+(q>0n?1:0)+(r>0n?1:0)<=1)return true;
  if(p<=0n){[a,d]=[d,a];[p,r]=[r,p]}
  else if(q<=0n){[a,b]=[b,a];[q,r]=[r,q]}
  assert(a>0n&&p>0n&&q>0n,"pivot");
  const T=a*r+p*q;return T<=0n||T*T<=(a*b-p*p)*(a*d-q*q);
 }
 function single(i,j,k){
  for(let a=0;a<3;a++)for(let b=0;b<3;b++){
   const x=3*i+a,y=3*j+b,xy=x*H+y;if(!ok[xy])continue;
   for(let t=0;t<3;t++){
    const z=3*k+t,xz=x*H+z,yz=y*H+z;if(!ok[xz]||!ok[yz])continue;
    if(cp(hs[x].u,hs[y].u,hs[z].u,c[xy],c[xz],c[yz]))return true;
   }
  }
  return false;
 }
 function det(M){if(M.length===0)return 1n;if(M.length===1)return M[0][0];return sum(M[0].map((x,j)=>(j%2?-1n:1n)*x*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))))}
 function independent(ids,bits){
  const M=ids.map((i,s)=>ids.map((j,t)=>{
   let z=0n;
   for(let v=0;v<2;v++){
    const x=hs[3*i+(v^bits[s])],y=hs[3*j+(v^bits[t])];
    z+=x.n*y.n-25n*sum(graph.edges.map(([a,b])=>x.v[a]*y.v[b]+x.v[b]*y.v[a]));
   }return z;
  }));
  for(let bits=1;bits<8;bits++){
   const I=[0,1,2].filter(i=>bits>>i&1),m=I.length,K=I.map(i=>[...I.map(j=>M[i][j]),-1n]);K.push([...I.map(()=>1n),0n]);
   const D=det(K);if(D===0n)continue;
   const num=j=>det(K.map((r,i)=>r.map((x,k)=>k===j?(i===m?1n:0n):x)));
   if(I.every((_,j)=>num(j)*D>0n)&&num(m)*D<0n)return false;
  }return true;
 }
 let total=0,paired=0,extra=0,checked=0,example=null,edgewise=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++){
  total++;const ij=i*N+j,ik=i*N+k,jk=j*N+k;
  if(!pok[ij]||!pok[ik]||!pok[jk])continue;
  let w=null,edge=false;
  for(let a=0;a<2&&!w;a++)for(let b=0;b<2&&!w;b++){
   if(!(pok[ij]>>a&1)||!(pok[ik]>>b&1)||!(pok[jk]>>(a^b)&1))continue;
   edge=true;
   if(cp(ps[i],ps[j],ps[k],pc[a][ij],pc[b][ik],pc[a^b][jk]))w=[0,a,b];
  }
  if(edge)edgewise++;
  if(!w)continue;paired++;
  if(single(i,j,k))continue;extra++;
  if(extra===1||extra%997===0){assert(independent([i,j,k],w),"independent mismatch");checked++}
  if(!example)example={centers:[i,j,k],orientations:w,slack:[ps[i],ps[j],ps[k]].map(String),cross:[pc[w[1]][ij],pc[w[2]][ik],pc[w[1]^w[2]][jk]].map(String)};
 }
 assert(total===23842524,"total");
 return {centers:N,total,pairedEdgewise:edgewise,paired,extra,independentChecks:checked,example};
}
console.log(JSON.stringify(census(readFileSync(process.argv[2],'utf8'),readFileSync(process.argv[3],'utf8'),JSON.parse(readFileSync(process.argv[4],'utf8')),JSON.parse(readFileSync(process.argv[5],'utf8'))),null,2));
