'use strict';
const G=require('./four-new-charts.js'),L=require('./four-new-lines.js');
const add=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0)+(q[i]||0)),sc=(p,k)=>p.map(v=>v*k),sub=(p,q)=>add(p,sc(q,-1)),mul=(p,q)=>{const r=Array(p.length+q.length-1).fill(0);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]+=p[i]*q[j];return r;};
function primitive(p){while(p.length&&!p.at(-1))p.pop();if(!p.length)return [];if(!p.every(Number.isSafeInteger))throw Error('inexact polynomial');const d=p.reduce((v,x)=>G.gcd(v,x),0)*Math.sign(p.at(-1));return p.map(x=>x/d);}
const divisors=a=>{const d=[];for(let i=1;i*i<=a;i++)if(a%i===0){d.push(i);if(i*i!==a)d.push(a/i);}return d;};
function factors(p){
 p=primitive([...p]);if(p.length<2)return [];if(p.length===2)return [p];
 if(!p[0])return [[0,1],...factors(p.slice(1))];
 if(p.length===3){const [c,b,a]=p,D=b*b-4*a*c;if(D<0)return [p];if(!Number.isSafeInteger(D))throw Error('inexact discriminant');
  const n=Math.floor(Math.sqrt(D));return n*n===D?[primitive([b-n,2*a]),primitive([b+n,2*a])]:[p];}
 if(p.length!==4)throw Error('quartics should cancel');
 const [d,c,b,a]=p;
 for(const q of divisors(a))for(const n of divisors(Math.abs(d)))for(const t of [n,-n])if(G.gcd(t,q)===1){
  if(((BigInt(a)*BigInt(t)+BigInt(b)*BigInt(q))*BigInt(t)+BigInt(c)*BigInt(q)**2n)*BigInt(t)+BigInt(d)*BigInt(q)**3n===0n)
   return [primitive([-t,q]),...factors([a*t*t+b*t*q+c*q*q,a*t*q+b*q*q,a*q*q])];
 }
 return [p];
}
function graph(C){
 const {K,D,rows,free}=L.generic(C),N=rows.length,H=rows.map(r=>sub(sc(r.L,4*D),mul(r.X,r.X)));
 const generic=Array.from({length:N},()=>Array(N).fill(false)),special=new Map();
 for(let i=0;i<N;i++)for(let j=0;j<=i;j++){
  const m=sub(sc(add(rows[i].L,rows[j].L),4*D),sc(mul(rows[i].X,rows[j].X),2)),hh=sc(mul(H[i],H[j]),4);
  for(const d of K){
   const dx=sub(m,sc(d,4*D)),p=primitive(sub(mul(dx,dx),hh));
   if(p.length===0){generic[i][j]=generic[j][i]=true;break;}
   for(const h of factors(p)){const k=h.join(',');if(!special.has(k))special.set(k,{h,edges:[]});special.get(k).edges.push([i,j]);}
  }
 }
 return {generic,special,free,N};
}
function feasible(M){
 const rows=M.map((a,i)=>[i,a[i]?2:1]);
 function choose(pool,n){if(n>=13)return true;let left=pool.reduce((v,q)=>v+q[1],0);for(let i=0;i<pool.length;i++){
  if(n+left<13)break;const [a,k]=pool[i];if(choose(pool.slice(i+1).filter(([b])=>M[a][b]),n+k))return true;left-=k;
 }return false;}
 return choose(rows,0);
}
function signedCandidates(C){
 const z=graph(C),bad=[];let counts={},relaxedGeneric=feasible(z.generic);
 for(const {h,edges}of z.special.values()){counts[h.length-1]=(counts[h.length-1]||0)+1;const M=z.generic.map(r=>[...r]);
  for(const [i,j]of edges)M[i][j]=M[j][i]=true;
  if(feasible(M))bad.push(h);
 }
 return {N:z.N,counts,relaxedGeneric,bad};
}
module.exports={add,sc,sub,mul,primitive,factors,graph,feasible,signedCandidates};