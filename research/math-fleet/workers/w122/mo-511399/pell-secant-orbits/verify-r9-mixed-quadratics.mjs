function checkTwistedQuadratics(num,den,cIn,sIn,tIn){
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

 const r=q(num,den),c=q(cIn),s0=q(sIn),t0=q(tIn),p=div(add(r,1),sub(r,1)),off=div(2,sub(r,1)),beta=div(mul(add(r,1),add(r,1)),mul(4,r)),gamma=div(mul(2,mul(r,r)),add(r,1));
 if(mul(c,sub(1,gamma))[0]===0n||sub(sub(mul(t0,t0),mul(gamma,mul(s0,s0))),mul(c,sub(1,gamma)))[0]!==0n)throw Error('Missing conic point');
 const D=clean([mul(-1,gamma),0,1]),S=clean([mul(s0,gamma),mul(-2,t0),s0]),T=clean([mul(-1,mul(t0,gamma)),mul(2,mul(gamma,s0)),mul(-1,t0)]),D2=times(D,D),D4=times(D2,D2);
 const N=scale(plus(times(S,S),scale(D2,mul(-1,c))),div(1,mul(c,beta))),Nb=plus(scale(N,p),scale(D2,off)),Nc=plus(plus(times(N,D2),times(Nb,D2)),scale(times(N,Nb),mul(r,r))),D6=times(D4,D2);
 function fiberSizes(a){const s=mul(c,add(1,mul(beta,a))),t=mul(c,add(1,mul(mul(beta,gamma),a)));return [s,t,div(t,s)].map(x=>roots(x).length)}
 const factors=[q(-1),div(-2,add(r,1)),div(-1,mul(r,r))].map(fiberSizes);if(factors.some(rr=>rr.some(v=>v)))throw Error('Additional split fibers '+JSON.stringify(factors));
 const hits=[],gcdInfo=[],candidates=new Map();
  function roots2(p){p=clean(p);if(p.length===2)return [div(mul(-1,p[0]),p[1])];if(p.length===3)return roots(sub(mul(p[1],p[1]),mul(4,mul(p[0],p[2])))).map(y=>div(sub(y,p[1]),mul(2,p[2])));return []}
 function gcdP(a,b){
 function simplify(u){while(u.length&&u.at(-1)===0n)u.pop();if(!u.length)return u;let g=0n;for(const t of u){g=gcd(g,t);if(g===1n)break}if(u.at(-1)<0n)g=-g;return g===1n?u:u.map(x=>x/g)}
 function ints(p){let l=1n;for(const v of p)l=l/gcd(l,v[1])*v[1];return simplify(p.map(v=>v[0]*(l/v[1])))}
 let x=ints(a),y=ints(b);
 if(x.length&&y.length){const P=1009n;let mod=p=>p.map(t=>Number((t%P+P)%P));let u=mod(x),v=mod(y);if(u.at(-1)&&v.at(-1)){while(v.length){while(u.length>=v.length){const off=u.length-v.length,lo=u.at(-1),hi=v.at(-1);u=u.map((n,i)=>(n*hi-(i>=off?lo*v[i-off]:0))%1009);while(u.length&&!u.at(-1))u.pop()}[u,v]=[v,u]}if(u.length===1)return [q(1)]}}
 while(y.length){while(x.length>=y.length){const z=x.length-y.length,lo=x.at(-1),hi=y.at(-1);x=simplify(x.map((t,i)=>t*hi-(i>=z?lo*y[i-z]:0n)))}[x,y]=[y,x]}return x.length?monic(x.map(v=>q(v))):[]}

 function height(type,k){
 if(type===0)return scale(plus(scale(D2,mul(2,k)),scale(N,mul(k,k))),1);
 if(type===1)return plus(plus(scale(D2,mul(beta,add(1,gamma))),scale(N,add(mul(mul(beta,beta),gamma),mul(k,k)))),scale(times(S,T),div(mul(2,k),c)));
 const coeff=type===2?beta:mul(beta,gamma),variable=type===2?S:T;
 return plus(plus(scale(D2,coeff),scale(times(variable,D),mul(2,k))),scale(N,mul(c,mul(k,k))))
 }
 for(let type=0;type<4;type++){
 function compute(k){const P=height(type,k);return times(plus(D4,times(Nb,P)),plus(D6,times(Nc,P)))}
 const xs=[0,1,2,3,4].map(v=>q(v)),samples=xs.map(compute),len=Math.max(...samples.map(v=>v.length)),m=(len-1)/2;
 const ps=Array.from({length:len},(_,i)=>interpolate(xs,samples.map(v=>v[i]??q(0))));const b=ps.at(-1);if(m%1)throw Error('Odd generic degree');
 function retain(k){const P=height(type,k),w=times(plus(D4,times(N,P)),compute(k));if(square(w))hits.push([type,key(k),P.map(key).join(',')]);candidates.set(type+','+key(k),true)}
 function rationalRoots(pp){let g=clean(pp);if(!g.length)throw Error('Infinite parameter');if(g.length>1){
 let rep=gcdP(g,g.slice(1).map((v,i)=>mul(i+1,v)));g=ratio(g,rep)[0]}let zs=[];if(g.length>1&&!g[0][0]){zs.push(q(0));g=g.slice(1)}
 if(g.length>3)throw Error('High rational root polynomial '+g.map(key).join(','));
 return [...zs,...roots2(g)]}
 // The degree-drop polynomial is the product of the known two leading quadratics.
 const topB=xs.slice(0,3).map(k=>plus(D4,times(Nb,height(type,k)))[8]??q(0)),topC=xs.slice(0,3).map(k=>plus(D6,times(Nc,height(type,k)))[12]??q(0));
 for(const a of [topB,topC])for(const k of roots2(interpolate(xs.slice(0,3),a)))retain(k);
 let bp=[q(1)],bs=scale(b,2),E=[[]],g=[];for(let i=1;i<=2*m;i++){
 bp=i===1?bs:times(times(bp,bs),bs);let v=times(bp,ps[len-1-i]);for(let j=1;j<i;j++)v=plus(v,scale(times(E[j],E[i-j]),q('-1/2')));E.push(v);
 if(i<=m||!v.length)continue;g=gcdP(g,v);for(;;){const h=gcdP(g,b);if(h.length<=1)break;g=ratio(g,h)[0]}
 if(g.length<=3)break;
 }
 gcdInfo.push([type,g.length-1]);for(const k of rationalRoots(g))retain(k)
 }
 const ds=[q(1),div(add(r,1),2),mul(r,r)], finite=[];
 function check(P,id){const w=times(plus(D4,times(N,P)),times(plus(D4,times(Nb,P)),plus(D6,times(Nc,P))));finite.push([id,square(w)]);}
 for(const [i,d] of ds.entries()){
 check(scale(D2,d),key(d));
 for(const h of [...ds.slice(i+1),beta,mul(beta,gamma)])check(plus(scale(D2,add(d,h)),scale(N,mul(d,h))),key(d)+'+'+key(h));
 }

 return {r:key(r),c:key(c),factors,gcdInfo,hits,tests:candidates.size,finite};
 }
const proof=checkTwistedQuadratics(9,1,'9/76',3,12);
if(JSON.stringify(proof.gcdInfo)!==JSON.stringify([[0,2],[1,0],[2,0],[3,0]])|| proof.hits.length!==1 || proof.hits[0][0]!==0 || proof.hits[0][1]!=='0' || proof.tests!==1)throw Error('Unexpected empty-support case');
const hits=proof.finite.filter(z=>z[1]).map(z=>z[0]);
if(proof.finite.length!==12 || JSON.stringify(hits)!==JSON.stringify(['1','5','81']))throw Error('Unexpected nonempty-support case');
console.log(proof);
