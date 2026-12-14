// W160: blend actual feasible halves at original vertices, then interpolate.
import {readFileSync} from 'node:fs';
function blendCensus(pair,sel,origins,graph,weighted,subdivided){
 const check=(p,m)=>{if(!p)throw Error(m)},sum=a=>a.reduce((s,x)=>s+x,0n),N=524;
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),v:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 const singles=[...sel.matchAll(/⟨(\d+), #\[([0-9, ]+)\]⟩/g)].map(([_,n,a])=>({n:BigInt(n),v:a.split(",").map(x=>BigInt(x.trim()))}));
 check(rows.length===N&&singles.length===485&&origins.length===N&&graph.edges.length===41,"shape");
 const weights=[[6,0,0],[0,6,0],[0,0,6],[3,3,0],[3,0,3],[0,3,3],[4,2,0],[2,4,0],[4,0,2],[2,0,4],[0,4,2],[0,2,4],[2,2,2]].map(w=>w.map(BigInt)),H=weights.length;
 const hs=[],original=[];
 for(let i=0;i<N;i++){
  const {n,v}=rows[i],o=origins[i],t=singles[97*o[1]+o[2]],den=n*t.n,w=v[0].map((a,j)=>(a+v[1][j])*t.n),choices=[v[0].map(a=>a*t.n),v[1].map(a=>a*t.n),t.v.map(a=>a*n)];
  original.push({den,choices});
  for(const c of weights){
   const h=Array.from({length:16},(_,j)=>sum(c.map((a,k)=>a*choices[k][j])));
   check(h.every((a,j)=>a>=0n&&a<=6n*w[j])&&2n*sum(h)===6n*den,"feasibility");
   const d=Array(16).fill(0n);for(const [a,b] of graph.edges){d[a]+=h[b];d[b]+=h[a]}
   hs.push({v:h,d,n:6n*den});
  }
 }
 const A=hs.map(h=>h.n*h.n-25n*sum(h.d.map((a,k)=>a*h.v[k]))),C=new Map();
 const cross=(i,j)=>{let key=i*H*N+j;if(!C.has(key))C.set(key,25n*sum(hs[i].d.map((a,k)=>a*hs[j].v[k]))-hs[i].n*hs[j].n);return C.get(key)};
 function cp(a,b,d,p,q,r){
  if(a<0n||b<0n||d<0n||p>0n&&p*p>a*b||q>0n&&q*q>a*d||r>0n&&r*r>b*d)return false;
  if(Number(p>0n)+Number(q>0n)+Number(r>0n)<=1)return true;
  if(p<=0n){[a,d]=[d,a];[p,r]=[r,p]}else if(q<=0n){[a,b]=[b,a];[q,r]=[r,q]}
  check(a>0n,"pivot");const T=a*r+p*q;return T<=0n||T*T<=(a*b-p*p)*(a*d-q*q);
 }
 const mat=(i,j,k,a,b,c)=>{let x=H*i+a,y=H*j+b,z=H*k+c;return [A[x],A[y],A[z],cross(x,y),cross(x,z),cross(y,z)]};
 const det=M=>M.length===0?1n:M.length===1?M[0][0]:sum(M[0].map((v,j)=>(j%2?-1n:1n)*v*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))));
 function independent(ids,indices){
  const W=ids.map((i,j)=>{let {den,choices}=original[i],w=weights[indices[j]];return {n:6n*den,v:Array.from({length:16},(_,k)=>sum(w.map((x,t)=>x*choices[t][k])))}}),M=W.map(u=>W.map(v=>u.n*v.n-25n*sum(graph.edges.map(([p,q])=>u.v[p]*v.v[q]+u.v[q]*v.v[p]))));
  for(let mask=1;mask<8;mask++){const I=[0,1,2].filter(i=>mask>>i&1),m=I.length,K=I.map(i=>[...I.map(j=>M[i][j]),-1n]);K.push([...I.map(()=>1n),0n]);const D=det(K);if(!D)continue;const num=j=>det(K.map((r,i)=>r.map((v,k)=>k===j?(i===m?1n:0n):v)));if(I.every((_,j)=>num(j)*D>0n)&&num(m)*D<0n)return false}
  return true;
 }
 const oldW=new Set(weighted.witnesses.map(w=>w.ids.join(","))),oldS=new Set(subdivided.witnesses.map(w=>w.ids.join(",")));check(oldW.size===61&&oldS.size===1,"prior");
 let total=0,single=0,paired=0,priorWeighted=0,priorSubdivision=0,remaining=0,tests=0;const witnesses=[];
 for(let j=1;j<=20;j++)for(let k=j+1;k<N;k++){
  total++;const ids=[0,j,k],m=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)m.push(mat(0,j,k,a,b,c));
  if(m.some(v=>cp(...v))){single++;continue}
  let old=false;for(const a of [0,1])for(const b of [0,1])if(cp(...m[3*a+b].map((x,i)=>x+m[9+3*(1-a)+(1-b)][i])))old=true;
  if(old){paired++;continue}if(oldW.has(ids.join(","))){priorWeighted++;continue}if(oldS.has(ids.join(","))){priorSubdivision++;continue}remaining++;
  let witness=null;
  // Search original plus pair midpoints, then all pair trisections and centroid.
  for(const h of [6,H]){for(let a=0;a<h&&!witness;a++)for(let b=0;b<h&&!witness;b++)for(let c=0;c<h&&!witness;c++){if(a<3&&b<3&&c<3||h===H&&a<6&&b<6&&c<6)continue;tests++;const v=mat(0,j,k,a,b,c);if(cp(...v)){const indices=[a,b,c];check(independent(ids,indices),"independent determinant mismatch");witness={ids,indices,stage:h,form:v.map(String)}}}if(witness)break}
  if(witness)witnesses.push(witness);
 }
 check(total===10250&&single===9379&&paired===5&&priorWeighted===61&&priorSubdivision===1&&remaining===804,"baseline");
 return {total,single,paired,priorWeighted,priorSubdivision,remaining,alternatives:H,weights:weights.map(v=>v.map(String)),feasibilityChecks:N*H,tests,added:witnesses.length,midpointAdded:witnesses.filter(w=>w.stage===6).length,witnesses};
}
const a=process.argv.slice(2).map(p=>readFileSync(p,'utf8')); console.log(JSON.stringify(blendCensus(a[0],a[1],...a.slice(2).map(JSON.parse)),null,2));
