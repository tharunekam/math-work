'use strict';
function main(assert){
 const S=1n<<320n,sg=x=>x<0n?-1n:x>0n?1n:0n,abs=x=>x<0n?-x:x,gcd=(x,y)=>y?gcd(y,x%y):abs(x);
 function trim(p){while(p.length&&!p.at(-1))p.pop();return p;}
 function prim(p,lead=false){trim(p);if(!p.length)return p;const d=p.reduce(gcd,0n)*(lead?sg(p.at(-1)):1n);return p.map(x=>x/d);}
 const add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+(q[i]||0n))),sc=(p,n)=>trim(p.map(x=>x*n));
 function mul(p,q){const a=Array(p.length+q.length).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]+=p[i]*q[j];return trim(a);}
 // Preserve the signs of the exact rational remainders.
 function rem(p,q){while(p.length>=q.length){const d=p.length-q.length,u=p.at(-1),v=q.at(-1);p=prim(add(sc(p,abs(v)),Array(d).fill(0n).concat(sc(q,-sg(v)*u))));}return p;}
 function pgcd(p,q){while(q.length)[p,q]=[q,rem(p,q)];return prim(p,true);}
 function quotient(p,q){const r=Array(p.length-q.length+1).fill(0n);while(p.length>=q.length){const d=p.length-q.length,k=p.at(-1)/q.at(-1);assert.equal(q.at(-1)*k,p.at(-1));r[d]=k;p=add(p,Array(d).fill(0n).concat(sc(q,-k)));}assert.equal(p.length,0);return prim(r,true);}
 const deriv=p=>trim(p.slice(1).map((x,i)=>x*BigInt(i+1))),cache=new Map();
 function chain(p){const f=prim(p.slice(),true),k=f.join();if(cache.has(k))return cache.get(k);if(f.length<2)return [f];const h=quotient(f,pgcd(f,deriv(f))),s=[h,deriv(h)];for(;;){const r=sc(rem(s.at(-2),s.at(-1)),-1n);if(!r.length)break;s.push(r);}cache.set(k,s);return s;}
 function ev(p,x,d=S){let z=0n,w=1n;for(let i=p.length-1;i>=0;i--){z=z*x+w*p[i];w*=d;}return z;}
 function variation(q,x){let last=0n,n=0;for(const p of q){const v=sg(ev(p,x));if(v){if(last&&v!==last)n++;last=v;}}return n;}
 function count(p,i){if(p.length<2)return 0;const c=chain(p);return variation(c,i[0])-variation(c,i[1])+Number(ev(c[0],i[0])===0n);}
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,pt=k=>[BigInt(k)*S,BigInt(k)*S],plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]],times=(a,k)=>k>=0n?[a[0]*k,a[1]*k]:[a[1]*k,a[0]*k],floor=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ceil=(a,b)=>-floor(-a,b),div=(a,k)=>[floor(a[0],k),ceil(a[1],k)],overlap=(a,b)=>a[0]<=b[1]&&b[0]<=a[1],meet=(a,b)=>[max(a[0],b[0]),min(a[1],b[1])];
 function product(a,b){const r=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [floor(r.reduce(min),S),ceil(r.reduce(max),S)];}
 function sqrt(n){if(!n)return 0n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)>>1n;if(b>=a){assert(a*a<=n&&(a+1n)*(a+1n)>n);return a;}a=b;}}
 const checks={isolated:0,common:0,zero:0,old:0,unit:0,seed:0,tangent:0,sixth:0};
 function solve(a,b,c,tangent){
  if(a<0n)return solve(-a,-b,times(c,-1n),tangent);
  if(!a)return !b?[]:[b>0n?div(times(c,-1n),b):div(c,-b)];
  const d=minus(pt(b*b),times(c,4n*a));if(d[1]<0n)return [];
  if(overlap(d,pt(0))){assert(tangent());checks.tangent++;}
  const l=sqrt(max(0n,d[0])*S),h=sqrt(d[1]*S)+1n;
  return [[l,h],[-h,-l]].map(v=>div(plus(pt(-b),v),2n*a));
 }
 const common=(x,p,i=x.i)=>count(pgcd(x.p,p),i)===1;
 function isolate(i,p){p=chain(p)[0];assert.equal(count(p,i),1);checks.isolated++;return {i,p};}
 function positive(xs){const out=[];for(const x of xs.sort((a,b)=>Number(sg(a.i[0]-b.i[0])))){
   if(overlap(x.i,pt(0))){assert.equal(ev(x.p,0n),0n);checks.zero++;continue;}
   if(x.i[1]<0n)continue;const y=out.at(-1);if(!y||!overlap(x.i,y.i)){out.push(x);continue;}
   const i=meet(x.i,y.i);assert(common(x,y.p,i));checks.common++;y.i=i;
  }return out;}
 const types=[{d:1n,b:[-2n,-1n,1n,2n],v:[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]]},{d:3n,b:[-3n,0n,3n],v:[[1,1],[-1,2],[-2,1],[-1,-1],[1,-2],[2,-1]]}];
 const old=[1n,3n,4n];
 function primary(T){const xs=[];
  function put(a,b,c){const p=prim([c,b,a],true);if(p.length>1)for(const i of solve(a,b,pt(c),()=>b*b===4n*a*c))xs.push(isolate(i,p));}
  for(const k of old){for(const r of old)put(k*T.d,0n,-r);for(const b of T.b)put((k-1n)*T.d,-b,-1n);}
  for(const U of types)for(const b of T.b)for(const c of T.b)for(const e of U.b)for(const f of U.b){const i=b-c,j=e-f;if(i*j<=0n)continue;const d=T.d*j*j-U.d*i*i,n=e*i*j-b*j*j;if(d)put(0n,d,-n);else if(!n)assert(T.d===U.d&&i===j);}
  return positive(xs);
 }
 // Eliminate t from At²+Bt+C=0 and Eu²+bu=Dt²+ct.
 function polynomial(t,D,c,E,b){const [C,B,A=0n]=t.p;if(!A)return [-D*C*C+c*C*B,b*B*B,E*B*B];const h=A*c-D*B,v=[D*C,A*b,A*E];return h?add(add(sc(mul(v,v),A),sc(v,B*h)),[C*h*h]):v;}
 const quad=(i,D,b,c)=>plus(plus(times(product(i,i),D),times(i,b)),pt(c)),norm=(a,b)=>plus(plus(product(a,a),product(a,b)),product(b,b)),dist=(v,w)=>norm(minus(v[0],w[0]),minus(v[1],w[1]));
 function oldSpoke(T,x){for(const b of T.b)for(const r of old)if(overlap(quad(x.i,T.d,b,1n),pt(r))){assert(common(x,[1n-r,b,T.d]));checks.old++;return true;}return false;}
 function grade(T,t){
  if(oldSpoke(T,t))return null;
  const pins=types[0].v.map(v=>v.map(pt)),pos=(x,v)=>({x,v,box:v.map(c=>times(x.i,BigInt(c)))}),seed=pos(t,T.v[0]),base=pins.concat([seed.box]),sites=[];
  for(const U of types){const xs=[];
   for(const c of T.b)for(const b of U.b){const f=polynomial(t,T.d,c,U.d,b),cv=times(quad(t.i,T.d,c,0n),-1n);for(const i of solve(U.d,b,cv,()=>common(t,[b*b,4n*U.d*c,4n*U.d*T.d])))xs.push(isolate(i,f));}
   for(const u of positive(xs)){if(oldSpoke(U,u))continue;
    if(overlap(quad(u.i,U.d,0n,0n),pt(1))){assert(common(u,[-1n,0n,U.d]));checks.unit++;continue;}
    for(const v of U.v){const z=pos(u,v);if(z.box.every((a,j)=>overlap(a,seed.box[j]))){assert(U.d===T.d&&v.every((c,j)=>c===T.v[0][j]));assert(common(u,t.p,meet(u.i,t.i)));checks.seed++;continue;}sites.push(z);}
   }
  }
  sites.push({x:null,v:[0,0],box:[pt(0),pt(0)]});
  const initial=old.map(pt).concat(T.b.map(b=>quad(t.i,T.d,b,1n))),sp=sites.map(z=>base.map(v=>dist(z.box,v))),ed=sites.map((z,i)=>sites.slice(0,i).map(w=>dist(z.box,w.box)));
  const all=initial.concat(sp.flat(),ed.flat()).sort((a,b)=>Number(sg(a[0]-b[0]))),colors=new Map();let right=null,id=-1;
  for(const a of all){if(right===null||a[0]>right){id++;right=a[1];}else right=max(right,a[1]);colors.set(a,id);}
  const K=new Set(initial.map(a=>colors.get(a))),P=sp.map(row=>row.map(a=>colors.get(a))),E=ed.map(row=>row.map(a=>colors.get(a)));assert.equal(K.size,initial.length);
  const eligible=sites.map((_,i)=>i).filter(i=>new Set([...K,...P[i]]).size<=8),hist={},freqs={};let largest=7;
  function sixth(z){if(!z.x)return [0,0];return z.v.map((v,j)=>{if(!v)return 0;const [l,h]=z.box[j],a=ceil(6n*l,S);assert.equal(a,floor(6n*h,S));assert.equal(ev(z.x.p,a,6n*BigInt(v)),0n);checks.sixth++;return Number(a);});}
  function record(sel){
   const V=types[0].v.map(v=>v.map(c=>6*c)).concat([sixth(seed)],sel.map(i=>sixth(sites[i])));assert.equal(new Set(V.map(v=>v.join(','))).size,V.length);
   const C=new Map();for(let i=0;i<V.length;i++)for(let j=0;j<i;j++){const x=V[i][0]-V[j][0],y=V[i][1]-V[j][1],s=x*x+x*y+y*y;assert(s>0);C.set(s,(C.get(s)||0)+1);}
   if(C.size>8)return;const counts=[...C.values()].sort((a,b)=>a-b);assert.equal(counts.reduce((a,b)=>a+b,0),V.length*(V.length-1)/2);assert.equal(counts.filter(n=>n<=V.length).length,4);
   hist[V.length]=(hist[V.length]||0)+1;const k=V.length+'/'+counts.join(',');freqs[k]=(freqs[k]||0)+1;
  }
  function visit(sel,avail,C){largest=Math.max(largest,7+sel.length);if(sel.length>=10)record(sel);for(let j=0;j<avail.length;j++){const i=avail[j],q=new Set([...C,...P[i],...sel.map(k=>E[i][k])]);if(q.size<=8)visit([...sel,i],avail.slice(j+1),q);}}
  visit([],eligible,K);return {largest,hist,freqs};
 }
 const rows=[];for(const T of types){const roots=primary(T),good=roots.map(t=>grade(T,t)).filter(Boolean),big=good.filter(z=>z.largest>=17);assert.equal(roots.length,T.d===1n?23:15);assert.equal(good.length,T.d===1n?20:14);assert.equal(big.length,T.d===1n?1:3);for(const a of big){assert.equal(a.largest,19);assert.deepEqual(a.hist,{17:66,18:12,19:1});}rows.push({type:Number(T.d),primary:roots.length,eligible:good.length,big});}
 return {checks,rows};
}
console.log(JSON.stringify(main(require('node:assert/strict')),null,2));
