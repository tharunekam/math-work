// Piecewise greedy selectors; pinned original W160 graph and pair catalogue.
import {readFileSync} from 'node:fs';
function compute(pair,graph,rep){
 const sum=x=>x.reduce((a,b)=>a+b,0n),assert=(b,m)=>{if(!b)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),p:a.split(",").map((x,i)=>BigInt(x)+BigInt(b.split(",")[i]))}));
 assert(rows.length===524&&rep.witnesses.length===399&&graph.edges.length===41,"inputs");
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),norm=x=>{const g=x.reduce(gcd,0n);return x.map(t=>t/g)};
 const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const cross=(a,b)=>sum(graph.edges.map(([i,j])=>a[i]*b[j]+a[j]*b[i]));
 function cop(M){
  for(let i=0;i<3;i++)if(M[i][i]<0n)return false;
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(M[i][j]<0n&&M[i][j]**2n>M[i][i]*M[j][j])return false;
  for(let i=0;i<3;i++){const j=(i+1)%3,k=(i+2)%3;if(M[i][j]<0n&&M[i][k]<0n){const a=M[i][i],p=-M[i][j],q=-M[i][k],P=a*M[j][j]-p*p,Q=a*M[k][k]-q*q,T=p*q-a*M[j][k];return T<=0n||T*T<=P*Q}}
  return true;
 }
 function clip(poly,L){const out=[];for(let i=0;i<poly.length;i++){let a=poly[i],b=poly[(i+1)%poly.length],u=dot(a,L),v=dot(b,L);if(u>=0n)out.push(a);if(u*v<0n)out.push(norm(a.map((x,j)=>abs(v)*x+abs(u)*b[j])))}return out.filter((a,i)=>!i||a.join()!=out[i-1].join()).filter((a,i,r)=>i!==r.length-1||i===0||a.join()!=r[0].join())}
 const base=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
 let polygons=0,triangles=0,passes=0,nonextreme=0;const witnesses=[],failed=[];
 for(const w of rep.witnesses){
  const r=w.ids.map(i=>rows[i]),D=2n*r.reduce((a,b)=>a*b.n,1n),C=r.map(v=>v.p.map(x=>x*(D/v.n)));
  assert(C.every(c=>sum(c)===D),"capacity");
  const n=BigInt(w.n),p=w.capacity.map(BigInt),h=w.half.map(BigInt);
  assert(sum(p)===n&&2n*sum(h)===n&&h.every((x,i)=>0n<=x&&x<=p[i]),"repair");
  if(h.filter((x,i)=>x>0n&&x<p[i]).length>1)nonextreme++;
  const order=Array.from({length:16},(_,i)=>i).sort((i,j)=>{const t=h[j]*(p[i]||1n)-h[i]*(p[j]||1n);return t>0n?1:t<0n?-1:i-j});
  const pre=[0n,0n,0n];let ok=true;const leaves=[];
  for(let k=0;k<16;k++){
   const j=order[k],next=pre.map((x,i)=>x+C[i][j]),L=pre.map(x=>D/2n-x),R=next.map(x=>x-D/2n),poly=clip(clip(base,L),R);
   pre.splice(0,3,...next);
   if(poly.length===0)continue;
   polygons++;
   const vertices=poly.map(x=>{assert(dot(x,L)>=0n&&dot(x,R)>=0n,"clip");const cap=Array.from({length:16},(_,j)=>sum(C.map((c,i)=>x[i]*c[j]))),d=D*sum(x),half=Array(16).fill(0n);let rem=d/2n;for(const i of order){half[i]=cap[i]<rem?cap[i]:rem;rem-=half[i]}assert(rem===0n&&half.every((a,i)=>0n<=a&&a<=cap[i]),"greedy");return {d,half}});
   const fans=[];for(let i=1;i<Math.max(2,poly.length-1);i++){const ids=[0,Math.min(i,poly.length-1),Math.min(i+1,poly.length-1)],v=ids.map(j=>vertices[j]),M=v.map(a=>v.map(b=>a.d*b.d-25n*cross(a.half,b.half)));triangles++;const good=cop(M);if(good)passes++;else ok=false;fans.push({ids,slack:M.map(a=>a.map(String)),good})}
   leaves.push({pivot:j,barycentric:poly.map(a=>a.map(String)),fans});
  }
  (ok?witnesses:failed).push(ok?{ids:w.ids,order,leaves}:{ids:w.ids});
 }
 return {polygons,triangles,passes,nonextreme,covered:witnesses.length,failed:failed.length,witnesses,unresolved:failed}
}
const [p,g,r]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(compute(p,JSON.parse(g),JSON.parse(r)),null,2));
