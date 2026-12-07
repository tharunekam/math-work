'use strict';
function gcd(x,y){while(y){const t=x%y;x=y;y=t;}return Math.abs(x);}
function classify(tn,td,p=0,depth=1){
 const numbers=new Map(),zeroKey='0/1';
 function F(n,d=1){
   if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||!d)throw Error('rational overflow');
   if(d<0){n=-n;d=-d;}
   if(p){let a=((d%p)+p)%p,b=p,s=1,t=0;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[s,t]=[t,s-q*t];}if(a!==1)throw Error('denominator');n=((n%p)*(s%p)%p+p)%p;d=1;}
   else{const g=gcd(n,d);n/=g;d/=g;}
   const k=n+'/'+d;if(!numbers.has(k))numbers.set(k,{n,d,k});return numbers.get(k);
 }
 const z=F(0),one=F(1),neg=x=>F(-x.n,x.d),plus=(x,y)=>{if(!Number.isSafeInteger(Math.abs(x.n*y.d)+Math.abs(y.n*x.d)))throw Error("addition bound");return F(x.n*y.d+y.n*x.d,x.d*y.d);},times=(x,y)=>F(x.n*y.n,x.d*y.d),sub=(x,y)=>plus(x,neg(y)),div=(x,y)=>F(x.n*y.d,x.d*y.n);
 const tau=F(tn,td);if(tau===z)throw Error('nonzero determinant required');const E=[z,one,neg(one)],inside=x=>E.includes(x),sg=x=>p?x.n<=p/2:x.n>0;
 function normalize(v){const x=v[2]===z?v[0]:v[2];return sg(x)?v:v.map(neg);}
 const col=x=>x[0].k+','+x[2].k,key=x=>x.map(s=>s.k).join(',');
 const rot=x=>normalize([x[1],neg(x[0]),x[3],neg(x[2])]);
 const trace=x=>plus(x[0],x[3]);
 function matrix(a,c,e){const d=sub(e,a);return normalize([a,div(sub(times(a,d),tau),c),c,d]);}
 function translate(x,dir){const [a,b,c,d]=x;return normalize([a,plus(b,times(dir,a)),c,plus(d,times(dir,c))]);}
 const queue=[],active=new Set();
 function add(a,c){if(c===z)return;let m=matrix(a,c,z),i=col(m);if(!active.has(i)){active.add(i);queue.push([m[0],m[2]]);}}
 for(let c of [one,F(2),F(1,2)]){for(let e of E)for(let s of E)add(plus(e,times(s,c)),c);let a=plus(times(c,c),tau);add(a,c);add(neg(a),c);}
 add(neg(tau),one);
 let first=0;for(let stage=0;stage<depth;stage++){const end=queue.length;
   for(let i=first;i<end;i++)for(const e of E){const y=rot(matrix(queue[i][0],queue[i][1],e));add(y[0],y[2]);}first=end;}
 function mandatory(y){const x=rot(y);return (y[2]===z&&inside(trace(y)))||(x[2]===z&&inside(trace(x)));}
 function allowed(y){
   if(mandatory(y))return false;
   const x=rot(y);
   if(x[2]===one&&trace(x)===(x[0]===z?one:z)&&!active.has(col(x)))return false;
   if(y[2]===z||active.has(col(y)))return true;
   return !E.some(e=>E.some(s=>plus(e,times(s,y[2]))===trace(y)));
 }
 const src=[],all=[],Y=[],ids=new Map();
 function id(y){const k=key(y);if(!ids.has(k)){ids.set(k,Y.length);Y.push(y);}return ids.get(k);}
 function moves(x){return [x,translate(x,one),translate(x,neg(one)),rot(x)];}
 for(const [a,c]of queue)for(const e of E){const x=matrix(a,c,e),vs=moves(x).filter(allowed).map(id);src.push(x);all.push(vs,vs);}
 const L=Array(all.length).fill(-1),R=Array(Y.length).fill(-1);
 function extend(i,seen){for(const j of all[i])if(!seen.has(j)){seen.add(j);if(R[j]<0||extend(R[j],seen)){R[j]=i;L[i]=j;return true;}}return false;}
 for(let i=0;i<L.length;i++)extend(i,new Set());
 const missing=L.filter(x=>x<0).length,special=new Set();
 function factor(n){n=Math.abs(n);if(n<2)return;for(let q=2;q*q<=n;q+=q===2?1:2)
  if(n%q===0){if(q>=11)special.add(q);while(n%q===0)n/=q;}if(n>=11)special.add(n);}
 function keep(v){factor(v.d);if(v.n)factor(v.n);}
 function distinct(vs){for(const row of vs)for(const a of row)factor(a.d);
  for(let i=0;i<vs.length;i++)for(let j=0;j<i;j++)for(const sign of [1,-1]){
   let g=0n;for(let k=0;k<vs[i].length;k++){const a=vs[i][k],b=vs[j][k];let n=BigInt(a.n)*BigInt(b.d)-BigInt(sign)*BigInt(b.n)*BigInt(a.d);if(n<0n)n=-n;while(n){const v=g%n;g=n;n=v;}if(g===1n)break;}
   if(!g)throw Error('duplicate projective entry');if(g>BigInt(Number.MAX_SAFE_INTEGER))throw Error('factor bound');factor(Number(g));
  }
 }
 const r={tn,td,p,depth,columns:queue.length,requests:all.length,missing};
 if(missing){
  const seen=new Set(),reach=[];for(let i=0;i<L.length;i++)if(L[i]<0){seen.add(i);reach.push(i);}
  for(let i=0;i<reach.length;i++)for(const j of all[reach[i]]){const v=R[j];if(v<0)throw Error('missed augmenting path');if(!seen.has(v)){seen.add(v);reach.push(v);}}
  const B=[...new Set(reach.map(i=>Math.floor(i/2)))].map(i=>src[i]);
  const N=new Set(B.flatMap(x=>moves(x).filter(y=>!mandatory(y)).map(key)));
  r.obstruction=[B.length,N.size];if(N.size>=2*B.length){if(depth>=3)throw Error('open Hall witness '+[tn,td,p]);return classify(tn,td,p,depth+1);}
  if(!p){distinct(B);for(let b of B){keep(b[2]);for(let v of b)factor(v.d);}r.hall=B.map(b=>b.map(q=>q.k));}
 }else if(!p){
   distinct(queue);const chosen=L.map(j=>Y[j]);distinct(chosen);
   for(const y of chosen){
     const x=rot(y);for(const v of [...y,...x])factor(v.d);
     for(const u of [y,x]){
       if(u[2]!==z)keep(u[2]);else for(const e of E)keep(sub(trace(u),e));
     }
     if(!active.has(col(x))){
       keep(plus(x[2],one));keep(sub(x[2],one));
       if(x[2]===one){keep(x[0]);for(const e of E)keep(sub(trace(x),e));}
     }
     if(y[2]!==z&&!active.has(col(y)))for(const e of E)for(const s of E)
       keep(sub(sub(trace(y),e),times(s,y[2])));
   }
   for(const [a,c]of queue){keep(c);factor(a.d);}
   r.labels=src.map((x,i)=>[0,1].map(k=>moves(x).findIndex(y=>key(y)===key(Y[L[2*i+k]]))).join('')).join(',');
 }
 if(!p){factor(td);for(const bad of [-1,-2,-4,-6])keep(sub(tau,F(bad)));r.exceptionalPrimes=[...special].sort((a,b)=>a-b);}
 return r;
}
function smallTrace(p,t){
const mod=x=>(x%p+p)%p,sgn=v=>{v=v.map(mod);return (v.find(x=>x)>p/2?v.map(a=>mod(-a)):v).join(',');};
const sources=new Map();for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++){
 if(mod(a*d-b*c)!==t||![0,1,p-1].includes(mod(a+d)))continue;
 const M=[a,b,c,d];sources.set(sgn(M),[M,[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c]].map(sgn));
}
const rows=[...sources.values()],edges=rows.flatMap(v=>[v,v]),mate=new Map();
function aug(i,seen){for(const k of edges[i])if(!seen.has(k)){seen.add(k);if(!mate.has(k)||aug(mate.get(k),seen)){mate.set(k,i);return true;}}return false;}
for(let i=0;i<edges.length;i++)aug(i,new Set());
const used=new Set(mate.values()),seen=new Set(),queue=[];for(let i=0;i<edges.length;i++)if(!used.has(i)){seen.add(i);queue.push(i);}
for(let i=0;i<queue.length;i++)for(let t of edges[queue[i]]){const v=mate.get(t);if(v===undefined)throw Error('not maximal');if(!seen.has(v)){queue.push(v);seen.add(v);}}
const B=[...new Set(queue.map(i=>Math.floor(i/2)))],N=new Set(B.flatMap(i=>rows[i]));if(B.length&&N.size>=B.length*2)throw Error('no witness');
return {p,t,sources:rows.length,matched:mate.size,B:B.length,N:N.size};
}
function check(){
 const fractions=[...Array.from({length:10},(_,i)=>[i-8,1]).filter(x=>x[0]),...[1,-1,-3,-5,-7,-9,-11].map(x=>[x,4])],rows=[];
 for(const [a,b] of fractions){
  const q=classify(a,b),checks=[];
  for(let p of q.exceptionalPrimes){const t=((a%p)+p)%p,expect=[-1,-2,-4,-6].some(v=>(t-b*v)%p===0);
    if(!t)continue;const r=classify(a,b,p);if(Boolean(r.missing)!==expect)throw Error('specialization changes answer '+[a,b,p]);
    checks.push([p,r.columns,r.missing,...(r.obstruction||[])]);}
  rows.push({q,checks});
 }
 const physical=[2,3,5,7,11,13,17,19,23].flatMap(p=>Array.from({length:p-1},(_,i)=>smallTrace(p,i+1)));
 for(const r of physical){const predicted=r.p>=11?![-1,-2,-4,-6].some(t=>(r.t-t)%r.p===0):r.p===7&&[2,4].includes(r.t);if((r.matched===2*r.sources)!==predicted)throw Error("small classification");}
 return {rational:rows,physical};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={classify,check};
