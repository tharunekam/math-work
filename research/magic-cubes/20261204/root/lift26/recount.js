function recount26(files,K,v,ps){
 const A=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p,mb=(x,p)=>(x%p+p)%p,R=n=>Array.from({length:n},(_,i)=>i),key=P=>P?P.join(","):"O";
 const gs=[7,9,10].map(n=>({d:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:JSON.parse(files[`base${n}.json`]).ordinary}));
 function field(g,p){
  let d=Number(g.d%BigInt(p));A(d&&p>3,"good prime");let inv=Array(p).fill(0);inv[1]=1;for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i],p);
  let C=[null],c=mod(-432*d*d,p);for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(y*y-x*x*x-c,p)===0)C.push([x,y]);let ids=new Map(C.map((v,i)=>[key(v),i])),N=C.length;
  // Table-based repeated addition with an alternative slope sign convention.
  function plus(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=C[P],[u,v]=C[Q];if(x===u&&mod(y+v,p)===0)return 0;let m=mod((x===u?-3*x*x:y-v)*inv[mod(x===u?-2*y:x-u,p)],p),z=mod(m*m-x-u,p),w=mod(-y-m*(z-x),p),q=ids.get(key([z,w]));A(q!==undefined,"curve");return q}
  let G=g.G.map(P=>{let z=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!z[0][1]){A(!z[1][1],"pole");return 0}let i=ids.get(key(z.map(([a,b])=>mod(a*inv[b],p))));A(i!==undefined,"point");return i});
  let tab=G.map(q=>{let t=[0];for(let j=1;j<=N;j++)t.push(plus(t[j-1],q));A(!t[N],"Lagrange");return t});
  let ev=v=>v.reduce((q,x,i)=>plus(q,tab[i][Number(mb(BigInt(x),BigInt(N)))]),0);
  let ratio=P=>P?[mod(36*d+C[P][1],p),mod(36*d-C[P][1],p)]:[p-1,1],r=P=>{let [a,b]=ratio(P);return b?a*inv[b]%p:p};
  function subgroup(K){let H=K.map(ev),Q=[0],seen=new Set(Q);for(let i=0;i<Q.length;i++)for(let h of H){let z=plus(Q[i],h);if(!seen.has(z)){seen.add(z);Q.push(z)}}return Q}
  return {p,N,C,plus,ev,ratio,r,inv,subgroup};
 }


const F=gs.map(g=>ps.map(p=>field(g,p))), H=F.map((ff,a)=>ff.map(f=>f.subgroup(K[a])));
const gcd=(a,b)=>b?gcd(b,a%b):a;
const good=(a,b,c,p)=>mod(a[0]*b[0]*c[0]-a[1]*b[1]*c[1],p)===0;
let C=F.map((ff,a)=>{
 let components=[],left=new Set(ps.map((_,i)=>i));
 while(left.size){let comp=[left.values().next().value];left.delete(comp[0]);for(let i=0;i<comp.length;i++)for(let j of [...left])if(gcd(H[a][comp[i]].length,H[a][j].length)>1){comp.push(j);left.delete(j)}
 let gen=K[a].map(v=>comp.map(i=>ff[i].ev(v))),zero=comp.map(()=>0),Q=[zero],seen=new Set([zero.join(",")]);
 for(let i=0;i<Q.length;i++)for(let z of gen){let t=Q[i].map((x,j)=>ff[comp[j]].plus(x,z[j])),k=t.join(",");if(!seen.has(k)){seen.add(k);Q.push(t)}}
 let sizes=comp.map(i=>H[a][i].length),projections=comp.map((_,j)=>new Set(Q.map(z=>z[j])).size);
 A(JSON.stringify(sizes)===JSON.stringify(projections),"projection sizes");
 components.push({comp,Q,sizes,order:Q.length,ambient:sizes.reduce((s,t)=>s*t,1)})
 }return components;
});
A(C.slice(1).every(cc=>cc.every(c=>c.order===c.ambient)),"axes 9 and 10 full products");
let hist=ps.map((p,i)=>{
 let ff=F.map(a=>a[i]),base=ff.map((f,a)=>f.ev(v[a])),pts=ff.map((f,a)=>H[a][i].map(h=>({h,r:f.ratio(f.plus(base[a],h))}))),weights=new Map();
 for(let x of pts[0]){let n=0;for(let y of pts[1])for(let z of pts[2])if(good(x.r,y.r,z.r,p))n++;weights.set(x.h,n)}
 return weights;
});
let componentCounts=C[0].map(c=>c.Q.reduce((s,q)=>s+q.reduce((t,x,j)=>t*BigInt(hist[c.comp[j]].get(x)),1n),0n));
return {primes:ps,axes:C.map(cc=>cc.map(({comp,order,ambient,sizes})=>({primes:comp.map(i=>ps[i]),order,ambient,sizes}))),localCounts:hist.map(h=>[...h.values()].reduce((s,x)=>s+x,0)),componentCounts:componentCounts.map(String),count:String(componentCounts.reduce((a,b)=>a*b,1n))};
}
