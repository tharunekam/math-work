// Exact weighted selector mixture sample, W160. Inputs pinned in WEIGHTED-MIXTURES.md.
import {readFileSync} from 'node:fs';
function weightedCensus(pair,sel,origins,graph){
 const sum=a=>a.reduce((s,x)=>s+x,0n),check=(x,m)=>{if(!x)throw Error(m)},N=524,H=3*N;
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),v:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 const singles=[...sel.matchAll(/⟨(\d+), #\[([0-9, ]+)\]⟩/g)].map(([_,n,a])=>({n:BigInt(n),v:a.split(",").map(x=>BigInt(x.trim()))}));
 check(rows.length===N&&singles.length===485&&origins.length===N&&graph.edges.length===41,"shape");
 const hs=[];
 // Put all three alternatives at a vertex over one denominator (product).
 for(let i=0;i<N;i++){
  const {n,v}=rows[i],o=origins[i],t=singles[97*o[1]+o[2]],den=n*t.n;
  const w=v[0].map((a,j)=>(a+v[1][j])*t.n);
  for(const h of [v[0].map(a=>a*t.n),v[1].map(a=>a*t.n),t.v.map(a=>a*n)]){
   check(h.length===16&&h.every((a,j)=>a>=0n&&a<=w[j])&&2n*sum(h)===den,"feasibility");
   const d=Array(16).fill(0n);for(const [a,b] of graph.edges){d[a]+=h[b];d[b]+=h[a]}
   hs.push({v:h,d,n:den});
  }
 }
 const slack=(i,j)=>hs[i].n*hs[j].n-25n*sum(hs[i].d.map((a,k)=>a*hs[j].v[k]));
 const A=hs.map((_,i)=>slack(i,i)), C=new Map();
 const cross=(i,j)=>{const key=i*H+j;if(!C.has(key))C.set(key,-slack(i,j));return C.get(key)};
 function cp(a,b,d,p,q,r){
  if(a<0n||b<0n||d<0n||p>0n&&p*p>a*b||q>0n&&q*q>a*d||r>0n&&r*r>b*d)return false;
  if(Number(p>0n)+Number(q>0n)+Number(r>0n)<=1)return true;
  if(p<=0n){[a,d]=[d,a];[p,r]=[r,p]}else if(q<=0n){[a,b]=[b,a];[q,r]=[r,q]}
  check(a>0n,"pivot");const T=a*r+p*q;return T<=0n||T*T<=(a*b-p*p)*(a*d-q*q);
 }
 const mats=(i,j,k)=>{const out=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){let x=3*i+a,y=3*j+b,z=3*k+c;out.push([A[x],A[y],A[z],cross(x,y),cross(x,z),cross(y,z)])}return out};
 const mix=(m,n,a,b)=>m.map((v,i)=>a*v+b*n[i]);
 const det=M=>M.length===0?1n:M.length===1?M[0][0]:sum(M[0].map((v,j)=>(j%2?-1n:1n)*v*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))));
 function independent(ids,idx,jdx,a,b){
  const dec=t=>[Math.floor(t/9),Math.floor(t/3)%3,t%3],x=dec(idx),y=dec(jdx);
  const M=ids.map((i,s)=>ids.map((j,t)=>{
   let z=0n;for(const [v,coef] of [[x,a],[y,b]]){const u=hs[3*i+v[s]],h=hs[3*j+v[t]];z+=coef*(u.n*h.n-25n*sum(graph.edges.map(([p,q])=>u.v[p]*h.v[q]+u.v[q]*h.v[p])))}return z;
  }));
  for(let mask=1;mask<8;mask++){const I=[0,1,2].filter(i=>mask>>i&1),m=I.length,K=I.map(i=>[...I.map(j=>M[i][j]),-1n]);K.push([...I.map(()=>1n),0n]);const D=det(K);if(!D)continue;const num=j=>det(K.map((r,i)=>r.map((v,k)=>k===j?(i===m?1n:0n):v)));if(I.every((_,j)=>num(j)*D>0n)&&num(m)*D<0n)return false}
  return true;
 }
 let total=0,single=0,paired=0,unresolved=0,added=0;const witnesses=[];
 // Deterministic sample: all triples with i=0 and j<=20; disjoint from no claimed cells.
 for(let j=1;j<=20;j++)for(let k=j+1;k<N;k++){
  total++;const m=mats(0,j,k);
  if(m.some(v=>cp(...v))){single++;continue}
  let old=false;for(const a of [0,1])for(const b of [0,1])if(cp(...mix(m[3*a+b],m[9+3*(1-a)+(1-b)],1n,1n)))old=true;
  if(old){paired++;continue}unresolved++;
  let w=null;
  for(let x=0;x<27&&!w;x++)for(let y=x+1;y<27&&!w;y++)for(const [a,b] of [[1n,1n],[1n,2n],[2n,1n],[1n,3n],[3n,1n]]){let v=mix(m[x],m[y],a,b);if(cp(...v)){w={ids:[0,j,k],x,y,a:String(a),b:String(b),form:v.map(String)};check(independent(w.ids,x,y,a,b),"independent mismatch");break}}
  if(w){added++;witnesses.push(w)}
 }
 return {total,single,paired,unresolved,added,witnesses};
}
console.log(JSON.stringify(weightedCensus(readFileSync(process.argv[2],'utf8'),readFileSync(process.argv[3],'utf8'),JSON.parse(readFileSync(process.argv[4],'utf8')),JSON.parse(readFileSync(process.argv[5],'utf8'))),null,2));
