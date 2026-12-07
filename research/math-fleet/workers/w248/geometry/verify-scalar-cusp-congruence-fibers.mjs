import { prepareBorel, finiteDirections } from "./borel-chart-kernel.mjs";
function verifyFirstArrival(q,j=2) {
 const m=33,u=10,n=q*m,mod=v=>(v%n+n)%n,enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 if(j!==2||q<1||n**4>=2**53)throw Error("numeric bounds");
 const vals=[[3,1,1,0],[2,3,1,1],[1,3,1,2],[0,1,1,3],[3,-1,-1,0],[2,-3,-1,1],[1,-3,-1,2],[0,-1,-1,3]];
 const matrix=v=>v.map((a,k)=>mod(m*a+(k%3===0?u:0)));
 const rows=new Map();for(let i=0;i<8;i++){const a=matrix(vals[i]),k=enc(...a);if(!rows.has(k))rows.set(k,{a,phases:[]});rows.get(k).phases.push(i);}
 const dec=k=>{let d=k%n;k=(k-d)/n;let c=k%n;k=(k-c)/n;return [(k-k%n)/n,k%n,c,d];};
 const nb=([a,b,c,d])=>[[a,mod(b+a),c,mod(d+c)],[a,mod(b-a),c,mod(d-c)],[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c]];
 const id=enc(1,0,0,1),depth=new Map([[id,0]]),count=new Map([[id,1]]);let layer=[id],actual=[];
 for(let h=1;h<=17;h++){const next=[];for(const id of layer)for(const w of nb(dec(id))){const t=enc(...w);
  if(!depth.has(t)){depth.set(t,h);count.set(t,0);next.push(t);}
  if(depth.get(t)===h)count.set(t,count.get(t)+count.get(id));}
  layer=next;if(h<=16)for(const id of layer){const [a,b,c,d]=dec(id);if(a%m===u&&b%m===0&&c%m===0&&d%m===u)actual.push([id,h]);}
 }
 if(actual.length!==rows.size||actual.some(([id,h])=>h!==16||!rows.has(id)))throw Error("incorrect marked fiber first-arrivals");
 for(const [id,r] of rows){r.geodesics=count.get(id);if(r.geodesics!==8*r.phases.length)throw Error("incorrect signed word count");
  r.neighbors=nb(r.a).map(v=>depth.get(enc(...v))??18);const inward=new Set();for(const i of r.phases){if(i===0||i===4){inward.add(2);inward.add(3);}else if(i<=3)inward.add(1);else inward.add(0);}
  if(r.neighbors.some((v,k)=>(v===15)!==inward.has(k)))throw Error("incorrect predecessor marks");
 }
 return {q,m,n,rows:[...rows.values()]};
}
function factors(n){const f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let a=0;while(n%p===0){a++;n/=p;}f.push([p,a]);}if(n>1)f.push([n,1]);return f;}
function localOrbit(p,a){if(p===13)return p**(2*a-2)*(p*p-1)/2;
 const split=p!==2&&Array.from({length:p},(_,i)=>i).some(i=>i*i%p===13%p);return p**(2*a-1)*(p+(split?1:-1));}
function arithmeticFiber(q,m){let h=1,f=1,phi=1;for(const [p,a] of factors(q)){h*=localOrbit(p,a);f*=m%p?p**(3*a-2)*(p*p-1):p**(3*a);phi*=p**(a-1)*(p-1);}if(h*phi>f)throw Error("fraction exceeds Euler bound");return {q,m,orbit:h,fiber:f,totient:phi};}
function orbit(q){const mod=v=>(v%q+q)%q,enc=a=>a.reduce((s,v)=>s*q+v,0),c=[3,1,1,0].map(mod),seen=new Set([enc(c)]),queue=[c];
 for(let i=0;i<queue.length;i++){const [a,b,c,d]=queue[i];for(const row of [[d,-c,-b,a],[a-c,a+b-c-d,c,c+d],[a+c,-a+b-c+d,c,-c+d]]){const out=row.map(mod),k=enc(out);if(!seen.has(k)){seen.add(k);queue.push(out);}}}return seen.size;}
function verifyOrbits(){const rows=[];for(const q of [...Array.from({length:48},(_,i)=>i+1),64,65,81,121,125,169,256]){
 const a=arithmeticFiber(q,33),b=arithmeticFiber(q,360),h=orbit(q);if(h!==a.orbit||h!==b.orbit)throw Error("wrong conjugacy orbit for "+q);
 if(q<=20)for(const [m,u] of [[33,10],[360,109]]){let f=0;for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++)for(let d=0;d<q;d++){
  if(((u+m*a)*(u+m*d)-m*m*b*c-1)%(q*m)===0)f++;}
  if(f!==arithmeticFiber(q,m).fiber)throw Error("determinant fiber");}
 rows.push([q,h,a.fiber,b.fiber]);}return rows;}
function lastFiber(j,M) {let lo=0,hi=1;for(let k=1;k<j;k++)[lo,hi]=[hi,11*hi-lo];const m=3*hi,u=hi-lo,n=2*m,mod=x=>(x%n+n)%n;
 const ctx=prepareBorel(n,[1,0,0,1],M),g=ctx.g,targets=[];
 for(let k=0;k<16;k++){const x=k>>3,y=(k>>2)&1,z=(k>>1)&1,w=k&1,A=[mod(u+m*x),m*y,m*z,mod(u+m*w)];if(mod(A[0]*A[3]-A[1]*A[2])!==1)continue;
  const id=g.index[A[0]*n+A[2]],light=(x+w)%2===1&&((x*w-y*z)&1)===1;targets.push({Y:[x,y,z,w],matrix:A,id,light});}
 const wanted=new Set(targets.map(t=>t.id));let pairs=0;
 for(const L of finiteDirections(g)){const id=g.index[L[0]*n+L[2]];if(!wanted.has(id))continue;wanted.delete(id);const q=ctx.query(L);pairs+=q.pairs;
  for(const t of targets.filter(x=>x.id===id)){let [a,b,c,d]=t.matrix;const z=mod(L[3]*a-L[1]*c),h=mod(L[3]*b-L[1]*d);if(mod(-L[2]*a+L[0]*c)!==0)throw Error("wrong chart");
   const unit=g.inverse[z];t.length=q.out[g.cls[unit]*n+(g.flip[unit]?mod(-h):h)];}
  if(!wanted.size)break;
 }
 return {j,m,n,u,M,chartedPairs:pairs,targets};
}
const firstArrivals=Array.from({length:16},(_,i)=>verifyFirstArrival(i+1));const orbitCardinalities=verifyOrbits();const marks=[[2,31],[3,47]].map(([j,m])=>lastFiber(j,m));console.log(JSON.stringify({firstArrivals,orbitCardinalities,marks}));
