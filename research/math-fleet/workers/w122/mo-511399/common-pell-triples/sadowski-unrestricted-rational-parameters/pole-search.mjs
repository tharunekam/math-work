import {polynomialCurve,reducedSections} from '../sadowski-all-recurring-origins/section-arithmetic.mjs';

function eligible(d,max){const h=[384,768,640,896,768,896],out=[];for(let a=-max;a<=max;a++)for(let b=-max;b<=max;b++)for(let c=-max;c<=max;c++){if(([a,b,c].find(x=>x)||0)<=0)continue;const co=[a*(a-b-c),b*(b-a-c),c*(c-a-b),a*b,a*c,b*c],lo=co.reduce((z,m,i)=>z+m*(3*h[i]+(m<0?30:-92)),0);if(lo<=1536*(d/2+5))out.push([a,b,c,lo]);}return out;}



function makeRows(p){const words=d=>eligible(d,20).flatMap(w=>[0,1,2,3].map(t=>[...w.slice(0,3),t]));const list=words(52),origin=new Set(words(32).map(w=>w.join(','))),{P,Q,mul,sub}=polynomialCurve(p);const out=[];for(const r of reducedSections(p,list)){if(!r.x)throw Error('vertical');const [n,d]=r.x,A=[n,sub(n,mul(P,d)),sub(n,mul(Q,d))];if(A.some(a=>!a.length))throw Error('root');const h=Math.max(n.length,d.length)-1;if(h<=52)out.push({w:r.word,n,d,A,origin:h<=32&&origin.has(r.word.join(','))});}return {candidates:list.length,rows:out}}

function factorPolePairs(p,rows){
 const {add,sub,mul,sc,divide,gcd,inv,mod}=polynomialCurve(p);
 const ids=new Map,degree=[1],memo=new Map;
 function monic(a){return sc(a,inv[a.at(-1)]);}
 function rem(a,f){return divide(a,f)[1];}
 function power(a,n,f){let r=[1];while(n){if(n%2)r=rem(mul(r,a),f);n=Math.floor(n/2);if(n)a=rem(mul(a,a),f)}return r;}
 function key(a){return a.join(',');}
 function factor(a){
  a=monic(a);if(a.length<2)return [];let k=key(a);if(memo.has(k))return memo.get(k);const n=a.length-1;
  const put=arr=>{memo.set(k,arr);return arr};
  const split=d=>put([...factor(d),...factor(divide(a,d)[0])]);const derivative=a.slice(1).map((x,j)=>x*(j+1)%p);const g=gcd(a,derivative);if(g.length>1&&g.length<a.length)return split(g);if(g.length===a.length)throw Error('inseparable');
  const x=[0,1];let u=x;
  for(let d=1;2*d<=n;d++){u=power(u,p,a);const h=gcd(a,sub(u,x));if(h.length>1&&h.length<a.length)return split(h);if(h.length!==a.length)continue;
   let seed=383298481;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p}
   for(let it=0;it<200;it++){let rand=Array.from({length:n},rng),v=[1],t=power(rand,(p-1)/2,a);
    for(let j=0;j<d;j++){v=rem(mul(v,t),a);if(j+1<d)t=power(t,p,a)}
    let s=gcd(a,sub(v,[1]));if(s.length>1&&s.length<a.length)return split(s)}
   throw Error('equal degree splitting');}
  let id=ids.get(k);if(id===undefined){id=degree.length;degree.push(n);ids.set(k,id)}return put([id])
 }
 const vals=rows.map(r=>{const v=new Map;function entry(id){if(!v.has(id))v.set(id,[0,0,0]);return v.get(id)}let originSupport=new Set([0]),destinationSupport=new Set([0]);
  entry(0);for(let i=0;i<3;i++){v.get(0)[i]=r.d.length-r.A[i].length;for(let id of factor(r.A[i])){entry(id)[i]++;originSupport.add(id)}}for(let id of factor(r.d)){let a=entry(id);for(let j=0;j<3;j++)a[j]--;destinationSupport.add(id)}return {w:r.w,v,origin:r.origin,o:[...originSupport],d:[...destinationSupport]};});
 let pairs=[],examined=0;const zeros=[0,0,0];
 for(const o of vals)if(o.origin)for(const d of vals){examined++;if(o===d)continue;let total=0;function cost(id){let u=o.v.get(id)??zeros,h=d.v.get(id)??zeros;return h.some((v,j)=>v<u[j])?degree[id]:0}
   for(let id of o.o){total+=cost(id);if(total>2)break}if(total>2)continue;
   for(let id of d.d)if(!o.o.includes(id)){total+=cost(id);if(total>2)break}if(total<=2)pairs.push([o.w,d.w]);}
 return {p,examined,distinctIrreducibles:ids.size,pairs}
}

function separatePoleCount(p,rows){
 const {mul,sub,divide,gcd,inv,sc}=polynomialCurve(p);const monic=a=>sc(a,inv[a.at(-1)]),rad=a=>divide(a,gcd(a,a.slice(1).map((x,i)=>x*(i+1)%p)))[0];
 function lin(f){let h=f,out=new Uint8Array(p);for(let k=0;k<p;k++){while(h.length>1){let q=Array(h.length-1);q[q.length-1]=h.at(-1);for(let j=q.length-2;j>=0;j--)q[j]=(h[j+1]+q[j+1]*k)%p;if((h[0]+k*q[0])%p)break;h=q;out[k]++}}return out;}
 const memo=new Map;function linear(f){let k=monic(f).join(',');if(!memo.has(k))memo.set(k,lin(f));return memo.get(k)}
 const u=rows.map(r=>{let d=linear(r.d),a=r.A.map(linear),v=Array.from({length:p},(_,i)=>a.map(f=>f[i]-d[i]));v.push(r.A.map(f=>r.d.length-f.length));return {...r,v,denRad:rad(r.d)};});
 let pairs=[],afterLinear=0,afterDen=0,tested=0;
 for(let o of u)if(o.origin)for(let d of u){if(d===o)continue;tested++;let l=0;for(let k=0;k<=p;k++){const a=o.v[k],b=d.v[k];if(a[0]>b[0]||a[1]>b[1]||a[2]>b[2]){l++;if(l>2)break}}if(l>2)continue;afterLinear++;
 const compulsory=divide(d.denRad,gcd(o.d,d.denRad))[0];if(compulsory.length>3)continue;afterDen++;
 const inf=o.v[p].some((v,k)=>v>d.v[p][k])?1:0;let R=compulsory,ok=true;
 for(let i=0;i<3;i++){const A=mul(o.d,d.A[i]),B=mul(d.d,o.A[i]),den=divide(B,gcd(A,B))[0],smooth=rad(den);if(smooth.length-1+inf>2){ok=false;break}R=mul(R,divide(smooth,gcd(smooth,R))[0]);if(R.length-1+inf>2){ok=false;break}}
 if(ok)pairs.push([o.w,d.w]);}
 return {p,tested,afterLinear,afterDen,pairs}
}

export {makeRows,factorPolePairs,separatePoleCount};

