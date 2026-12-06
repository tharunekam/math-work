function generalConicTwo(num,den=1){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function q(a,b=1n){if(Array.isArray(a))return a;if(typeof a==='string'&&a.includes('/')){const s=a.split('/');a=s[0];b=s[1]}a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]}
 function add(x,y){x=q(x);y=q(y);return q(x[0]*y[1]+x[1]*y[0],x[1]*y[1])}
 function mul(x,y){x=q(x);y=q(y);return q(x[0]*y[0],x[1]*y[1])}
 function sub(x,y){return add(x,mul(-1,y))}
 function div(x,y){y=q(y);return mul(x,q(y[1],y[0]))}
 function key(x){return String(x[0])+(x[1]===1n?'':'/'+x[1])}
 function intSqrt(n){if(n<0n)return null;if(n<2n)return n;let a=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let b=(a+n/a)>>1n;if(b>=a)return a*a===n?a:null;a=b}}
 function roots(x){x=q(x);const a=intSqrt(x[0]),b=intSqrt(x[1]);return a===null||b===null?[]:a===0n?[q(0)]:[q(a,b),q(-a,b)]}
 function clean(p){p=p.map(x=>q(x));while(p.length&&p.at(-1)[0]===0n)p.pop();return p}
 function plus(p,r){return clean(Array.from({length:Math.max(p.length,r.length)},(_,i)=>add(p[i]??0,r[i]??0)))}
 function scale(p,v){return clean(p.map(x=>mul(x,v)))}
 function times(p,r){if(!p.length||!r.length)return [];const out=Array.from({length:p.length+r.length-1},()=>q(0));for(let i=0;i<p.length;i++)for(let j=0;j<r.length;j++)out[i+j]=add(out[i+j],mul(p[i],r[j]));return clean(out)}
 function square(p){p=clean(p);if(!p.length)return true;if(p.length%2!==1)return false;const n=(p.length-1)/2,r=roots(p[2*n]);if(!r.length)return false;const answer=new Array(n+1).fill(q(0));answer[n]=r[0];for(let k=2*n-1;k>=n;k--){const known=times(answer,answer)[k]??q(0);answer[k-n]=div(sub(p[k],known),mul(2,answer[n]))}return times(answer,answer).map(key).join()===p.map(key).join()}

 function ev(p,x){return p.reduceRight((v,c)=>add(mul(v,x),c),q(0))}
 function monic(p){return scale(p,div(1,p.at(-1)))}
 function ratio(a,b){const arr=[];a=clean(a);while(a.length>=b.length){const n=a.length-b.length,c=div(a.at(-1),b.at(-1));arr[n]=c;a=plus(a,Array(n).fill(q(0)).concat(scale(b,mul(-1,c))))}return [clean(Array.from(arr,x=>x??q(0))),a]}
 function interpolate(xs,ys){let p=[];for(let i=0;i<xs.length;i++){let r=clean([ys[i]]);for(let j=0;j<xs.length;j++)if(i!==j)r=scale(times(r,[mul(-1,xs[j]),1]),div(1,sub(xs[i],xs[j])));p=plus(p,r)}return p}
 function power(p,e){let a=[1];for(let i=0;i<e;i++)a=times(a,p);return a}
 const r=q(num,den),p=div(add(r,1),sub(r,1)),off=div(2,sub(r,1)),beta=div(mul(add(r,1),add(r,1)),mul(4,r)),gamma=div(mul(2,mul(r,r)),add(r,1)),D=clean([mul(-1,gamma),0,1]),S=clean([gamma,-2,1]),T=clean([mul(-1,gamma),mul(2,gamma),-1]),D2=times(D,D),D4=times(D2,D2);
 const N=scale(plus(times(S,S),scale(D2,-1)),div(1,beta)),Nb=plus(scale(N,p),scale(D2,off)),Nc=plus(plus(times(N,D2),times(Nb,D2)),scale(times(N,Nb),mul(r,r)));
 const powerDen=D4,samples=[q(0),q(1),gamma],candidates=new Map(),summary=[],high=[],families=[],allQG=[];let cases=0;
 function record(P){P=clean(P);candidates.set(P.map(key).join(','),P)}
 function fiber(x){const s=add(1,mul(beta,x)),t=add(1,mul(mul(beta,gamma),x)),ys=roots(s),yt=roots(t);if(!s[0]||!t[0])throw Error('Ramified');
 if(ys.length&&yt.length)return ys.flatMap(y=>yt.map(w=>clean([mul(-1,div(sub(w,1),sub(y,1))),1])));
 if(ys.length)return ys.map(y=>monic(plus(S,scale(D,mul(-1,y)))));
 if(yt.length)return yt.map(y=>monic(plus(T,scale(D,mul(-1,y)))));
 const v=roots(div(t,s));if(v.length)return v.map(y=>monic(plus(T,scale(S,mul(-1,y)))));return [monic(plus(N,scale(D2,mul(-1,x))))] }
 const shared=fiber(q(-1)),forms=[...shared,...fiber(div(-2,add(r,1))),...fiber(div(-1,mul(r,r)))],bRoots=[...shared,...samples.map(x=>clean([mul(-1,x),1])),...fiber(div(sub(1,mul(2,r)),mul(r,r))),null];
 function height(Q,U){const both=ratio(plus(times(Q,times(U,U)),scale(D4,-1)),N);if(both[1].length)throw Error('Numerator division');return both[0]}
  function roots2(p){p=clean(p);if(p.length===2)return [div(mul(-1,p[0]),p[1])];if(p.length===3)return roots(sub(mul(p[1],p[1]),mul(4,mul(p[0],p[2])))).map(y=>div(sub(y,p[1]),mul(2,p[2])));return []}
 function gcdP(a,b){
 function simplify(u){while(u.length&&u.at(-1)===0n)u.pop();if(!u.length)return u;let g=0n;for(const t of u){g=gcd(g,t);if(g===1n)break}if(u.at(-1)<0n)g=-g;return g===1n?u:u.map(x=>x/g)}
 function ints(p){let l=1n;for(const v of p)l=l/gcd(l,v[1])*v[1];return simplify(p.map(v=>v[0]*(l/v[1])))}
 let x=ints(a),y=ints(b);
 if(x.length&&y.length){const P=1009n;let mod=p=>p.map(t=>Number((t%P+P)%P));let u=mod(x),v=mod(y);if(u.at(-1)&&v.at(-1)){while(v.length){while(u.length>=v.length){const off=u.length-v.length,lo=u.at(-1),hi=v.at(-1);u=u.map((n,i)=>(n*hi-(i>=off?lo*v[i-off]:0))%1009);while(u.length&&!u.at(-1))u.pop()}[u,v]=[v,u]}if(u.length===1)return [q(1)]}}
 while(y.length){while(x.length>=y.length){const z=x.length-y.length,lo=x.at(-1),hi=y.at(-1);x=simplify(x.map((t,i)=>t*hi-(i>=z?lo*y[i-z]:0n)))}[x,y]=[y,x]}return x.length?monic(x.map(v=>q(v))):[]}
 function solveSquare(get,num,tag){
  cases++;  const raw=[q(0),q(1),q(2)].map(k=>{const a=ratio(plus(powerDen,times(Nb,get(k))),num);if(a[1].length)throw Error('Inexact support '+tag);return a[0]});
  const len=Math.max(...raw.map(v=>v.length)), polys=Array.from({length:len},(_,i)=>interpolate([q(0),q(1),q(2)],raw.map(p=>p[i]??q(0))));const top=polys.at(-1);
  for(const k of roots2(top))record(get(k));
  if((len-1)%2)return;
  const m=(len-1)/2,E=[[]],b=scale(top,2);let g=[];let bp=[q(1)];for(let i=1;i<=2*m;i++){
   if(i===1)bp=b;else bp=times(times(bp,b),b);
   let val=times(bp,polys[len-1-i]);for(let j=1;j<i;j++)val=plus(val,scale(times(E[j],E[i-j]),q('-1/2')));E.push(val);
   if(i<=m||!val.length)continue;
   g=gcdP(g,val);
   for(;;){const h=gcdP(g,top);if(h.length<=1)break;g=ratio(g,h)[0]}
   if(g.length<=3)break;
  }
  if(!g.length){families.push(tag);return}allQG.push([tag,g.map(key)]);
  while(g.length>1&&g[0][0]===0n){record(get(q(0)));g=g.slice(1)}if(g.length>3){const deriv=g.slice(1).map((v,i)=>mul(i+1,v)),rep=gcdP(g,deriv);g=ratio(g,rep)[0];if(g.length>3){high.push([tag,g.map(key)]);return}}
  for(const k of roots2(g))record(get(k));
 }
 for(let bits=0;bits<2**forms.length;bits++){const Q=forms.filter((_,i)=>(bits>>i)&1).reduce(times,[1]);const dQ=Q.length-1;if(dQ>8||dQ%2)continue;
 const deg=4-dQ/2,poss=samples.map(x=>roots(div(ev(powerDen,x),ev(Q,x))));if(poss.some(z=>!z.length))continue;
 let count=0;for(const y of poss[0])for(const w of poss[1])for(const t of poss[2]){const ys=[y,w,t],lead=Array(deg).fill(q(0)).concat([q(1)]),base=plus(lead,interpolate(samples,ys.map((v,i)=>sub(v,ev(lead,samples[i])))));
 if(base.length!==deg+1||key(base.at(-1))!=='1')continue;
 if(deg<=3){record(height(Q,base));count++;continue}
 function get(k){return height(Q,plus(base,scale(N,k)))}
 solveSquare(get,[1],'A,B square');
 for(const factor of bRoots){
 function remainder(h){const P=get(h),B=plus(powerDen,times(Nb,P));return factor?ratio(B,factor)[1]:[B[8]??q(0)]}
 const rs=[0,1,2].map(remainder);let n=Math.max(...rs.map(v=>v.length)),test=null;for(let j=0;j<n;j++){const eq=interpolate([q(0),q(1),q(2)],rs.map(u=>u[j]??q(0)));if(eq.length){test=eq;break}}
 if(!test)throw Error('Unrestricted root');for(const h of roots2(test))if(remainder(h).every(x=>x[0]===0n)){record(get(h));count++}
 }
 }summary.push([bits,count])}
 const hits=[];for(const [tag,P] of candidates){const f=times(plus(D4,times(N,P)),times(plus(D4,times(Nb,P)),plus(power(D,6),times(Nc,P))));if(square(f))hits.push(tag)}
 const known=[q(1),div(add(r,1),2),mul(r,r)].map(x=>scale(D2,x).map(key).join(','));
 return {r:key(r),candidates:candidates.size,hits,known,extra:hits.filter(t=>!known.includes(t)),missing:known.filter(t=>!hits.includes(t)),cases,families,high,summary}
 }

let candidates=0;
for(const [u,v] of [[2,1],[3,1],[3,2],[4,1],[9,1],[5,2],[5,1],[7,2],[7,1],[11,2],[6,1],[8,1],[10,1]]){
  const result=generalConicTwo(u,v);
  if(result.high.length||result.families.length||result.missing.length||result.extra.some(p=>p!=='')) throw Error('Unresolved case '+result.r);
  candidates+=result.candidates;
}
if(candidates!==485)throw Error('Candidate count');
console.log({conics:13,candidates});
