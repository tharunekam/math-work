// W160: exact midpoint subdivision, with independent direct-edge determinant verification.
import {readFileSync} from 'node:fs';
function subdivision(pair,sel,origins,graph,old,depth=3){
 const check=(p,m)=>{if(!p)throw Error(m)}, sum=a=>a.reduce((s,x)=>s+x,0n), N=524;
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),v:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 const singles=[...sel.matchAll(/⟨(\d+), #\[([0-9, ]+)\]⟩/g)].map(([_,n,a])=>({n:BigInt(n),v:a.split(",").map(x=>BigInt(x.trim()))}));
 check(rows.length===N&&singles.length===485&&origins.length===N&&graph.edges.length===41,"shape");
 const hs=[];
 for(let i=0;i<N;i++){
  const {n,v}=rows[i],o=origins[i],t=singles[97*o[1]+o[2]],den=n*t.n,w=v[0].map((a,j)=>(a+v[1][j])*t.n);
  for(const h of [v[0].map(a=>a*t.n),v[1].map(a=>a*t.n),t.v.map(a=>a*n)]){
   check(h.length===16&&h.every((a,j)=>a>=0n&&a<=w[j])&&2n*sum(h)===den,"feasibility");
   const d=Array(16).fill(0n);for(const [a,b] of graph.edges){d[a]+=h[b];d[b]+=h[a]}
   hs.push({v:h,d,n:den});
  }
 }
 const cache=new Map(), slack=(i,j)=>{const key=i*3*N+j;if(!cache.has(key))cache.set(key,hs[i].n*hs[j].n-25n*sum(hs[i].d.map((a,k)=>a*hs[j].v[k])));return cache.get(key)};
 function cp(a,b,d,p,q,r){
  if(a<0n||b<0n||d<0n||p>0n&&p*p>a*b||q>0n&&q*q>a*d||r>0n&&r*r>b*d)return false;
  if(Number(p>0n)+Number(q>0n)+Number(r>0n)<=1)return true;
  if(p<=0n){[a,d]=[d,a];[p,r]=[r,p]}else if(q<=0n){[a,b]=[b,a];[q,r]=[r,q]}
  check(a>0n,"pivot");const T=a*r+p*q;return T<=0n||T*T<=(a*b-p*p)*(a*d-q*q);
 }
 const mats=(i,j,k)=>{const out=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){let x=3*i+a,y=3*j+b,z=3*k+c;out.push([slack(x,x),slack(y,y),slack(z,z),-slack(x,y),-slack(x,z),-slack(y,z)])}return out};
 const mix=(m,n)=>m.map((v,i)=>v+n[i]);
 const basis=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
 const add=(u,v)=>u.map((x,i)=>x+v[i]);
 function children([u,v,w]){const a=add(u,v),b=add(u,w),c=add(v,w);return [[add(u,u),a,b],[a,add(v,v),c],[b,c,add(w,w)],[a,b,c]]}
 // Coefficients are barycentric in the *diagonally scaled* slack form, not physical
 // barycentric coordinates. The positive diagonal change of variables maps the
 // full nonnegative cone onto itself; normalizing recovers the physical simplex.
 function bil(m,u,v){return m[0]*u[0]*v[0]+m[1]*u[1]*v[1]+m[2]*u[2]*v[2]-m[3]*(u[0]*v[1]+u[1]*v[0])-m[4]*(u[0]*v[2]+u[2]*v[0])-m[5]*(u[1]*v[2]+u[2]*v[1])}
 function restrict(m,[u,v,w]){return [bil(m,u,u),bil(m,v,v),bil(m,w,w),-bil(m,u,v),-bil(m,u,w),-bil(m,v,w)]}
 let visited=0;
 function search(m,V,d){visited++;for(let j=0;j<m.length;j++)if(cp(...restrict(m[j],V)))return j;if(!d)return null;let out=[];for(const C of children(V)){const c=search(m,C,d-1);if(c===null)return null;out.push(c)}return out}
 const det=M=>M.length===0?1n:M.length===1?M[0][0]:sum(M[0].map((v,j)=>(j%2?-1n:1n)*v*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))));
 function detCP(M){for(let mask=1;mask<8;mask++){const I=[0,1,2].filter(i=>mask>>i&1),m=I.length,K=I.map(i=>[...I.map(j=>M[i][j]),-1n]);K.push([...I.map(()=>1n),0n]);const D=det(K);if(!D)continue;const num=j=>det(K.map((r,i)=>r.map((v,k)=>k===j?(i===m?1n:0n):v)));if(I.every((_,j)=>num(j)*D>0n)&&num(m)*D<0n)return false}return true}
 let leaves=0,maxDepth=0;
 // Independent verifier constructs mixed vertex numerators and denominators directly.
 function verify(ids,tree,V,dep){if(Array.isArray(tree)){check(tree.length===4,"incomplete partition");children(V).forEach((C,i)=>verify(ids,tree[i],C,dep+1));return}check(Number.isInteger(tree)&&tree>=0&&tree<27,"index");
  const dec=[Math.floor(tree/9),Math.floor(tree/3)%3,tree%3],h=ids.map((i,j)=>hs[3*i+dec[j]]);
  const W=V.map(u=>({n:sum(u.map((x,j)=>x*h[j].n)),v:Array.from({length:16},(_,k)=>sum(u.map((x,j)=>x*h[j].v[k])))}));
  const M=W.map(u=>W.map(v=>u.n*v.n-25n*sum(graph.edges.map(([p,q])=>u.v[p]*v.v[q]+u.v[q]*v.v[p]))));
  check(detCP(M),"independent leaf determinant mismatch");leaves++;maxDepth=Math.max(maxDepth,dep);
 }
 const prior=new Set(old.witnesses.map(w=>w.ids.join(",")));check(prior.size===61,"prior size");
 let total=0,single=0,paired=0,priorWeighted=0,remaining=0,added=0;const witnesses=[],depthCounts=Array(depth+1).fill(0);
 for(let j=1;j<=20;j++)for(let k=j+1;k<N;k++){
  total++;const m=mats(0,j,k);if(m.some(v=>cp(...v))){single++;continue}
  let oldPair=false;for(const a of [0,1])for(const b of [0,1])if(cp(...mix(m[3*a+b],m[9+3*(1-a)+(1-b)])))oldPair=true;
  if(oldPair){paired++;continue}const ids=[0,j,k];if(prior.has(ids.join(","))){priorWeighted++;continue}remaining++;
  for(let d=1;d<=depth;d++){const tree=search(m,basis,d);if(tree!==null){verify(ids,tree,basis,0);added++;depthCounts[d]++;witnesses.push({ids,tree});break}}
 }
 check(total===10250&&single===9379&&paired===5&&priorWeighted===61&&remaining===805,"baseline mismatch");
 return {total,single,paired,priorWeighted,remaining,depth,added,depthCounts,leaves,maxDepth,visited,witnesses};
}
const a=process.argv.slice(2).map(p=>readFileSync(p,'utf8')); console.log(JSON.stringify(subdivision(a[0],a[1],JSON.parse(a[2]),JSON.parse(a[3]),JSON.parse(a[4]),3),null,2));
