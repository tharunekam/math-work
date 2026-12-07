import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {polynomialCurve,reducedSections} from './section-arithmetic.mjs';
const expected=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));

function localLogs(p,N=80,L=9){
 const mod=x=>(x%p+p)%p,inv=x=>{for(let i=1;i<p;i++)if(mod(x*i)===1)return i;throw Error('inverse zero');},V=x=>[mod(x),...Array(N-1).fill(0)],add=(a,b,k=1)=>a.map((x,i)=>mod(x+k*b[i])),sc=(a,k)=>a.map(x=>mod(x*k)),val=a=>{let k=a.findIndex(x=>x);return k<0?N:k;},sh=(a,k)=>a.slice(k).concat(Array(k).fill(0));
 function mul(a,b){let c=V(0);for(let i=0;i<N;i++)if(a[i])for(let j=0;i+j<N;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return c;}
 function div(a,b){let c=V(0),u=inv(b[0]);for(let i=0;i<N;i++){let q=a[i];for(let j=0;j<i;j++)q-=c[j]*b[i-j];c[i]=mod(q*u);}return c;}
 function sqrt(a){const o=val(a);if(o===N)return V(0);if(o%2)throw Error('odd valuation');let b=sh(a,o),c=V(0);while(c[0]<p&&c[0]*c[0]%p!==b[0])c[0]++;if(c[0]===p)throw Error('nonsquare constant');let u=inv(2*c[0]);for(let j=1;j<N-o;j++){let q=b[j];for(let i=1;i<j;i++)q-=c[i]*c[j-i];c[j]=mod(q*u);}return Array(o/2).fill(0).concat(c).slice(0,N);}
 const D=V(0);D[2]=1;const v=add(V(5),sqrt(add(V(33),D,-1))),v2=mul(v,v),F=add(add(mul(v2,v2),sc(v2,76)),V(64)),G=add(add(sc(v2,5),sc(v,-2)),V(-40)),B=mul(F,G),n=add(add(v2,sc(v,-6)),V(-8)),e=sc(mul(mul(add(v,V(-4)),add(v,V(2))),F),6),f=sc(mul(v,mul(G,G)),4),a2=sc(add(e,f),-1),a4=mul(e,f);
 const am=[V(0),sc(add(add(sc(n,21),sc(D,13)),sc(add(v2,V(8)),-6)),inv(2)),add(sc(n,4),D)],r=[];
 for(let h=0;h<3;h++){let a=mul(B,add(D,am[h])),b=D.slice(),ord=[];for(let i=0;i<=3;i++){let k=Math.min(val(a),val(b));if(k===N)throw Error('precision');a=sh(a,k);b=sh(b,k);ord.push(val(a)-val(b));if(i===3)break;let c=add(mul(a,a),mul(a4,mul(b,b)),-1),d=sc(mul(mul(b,a),mul(add(a,mul(b,e),-1),add(a,mul(b,f),-1))),4);a=mul(c,c);b=d;}
 if(val(a)||val(b)<2)throw Error('not formal');let w=sqrt(div(b,a)),w2=mul(w,w),wp=w.slice(),u=[V(1)],log=V(0);for(let j=0;2*j+1<=L;j++){if(j){let z=sc(mul(a2,u[j-1]),2*j-1);if(j>1)z=add(z,sc(mul(a4,u[j-2]),2*j-2));u.push(sc(z,-inv(2*j)));}log=add(log,sc(mul(wp,u[j]),inv(2*j+1)));wp=mul(wp,w2);}r.push({ord,log:log.slice(0,L+1)});}
 const M=r.map(a=>[1,3,5].map(i=>a.log[i])),[[a,b,c],[d,e1,f1],[g,h,i]]=M,det=mod(a*(e1*i-f1*h)-b*(d*i-f1*g)+c*(d*h-e1*g));return{p,v0:v[0],rows:r,det};}

function isogenyAudit(){const E=[0,25189230,41751762],ells=[3,5,7,11,13,17,19,37,43,67,163];let cert=[];for(let p=5;p<2000&&cert.length<ells.length;p++){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))continue;const es=E.map(x=>x%p);if(new Set(es).size<3)continue;let sq=new Set(Array.from({length:p},(_,i)=>i*i%p)),n=1;for(let i=0;i<p;i++){const y=es.reduce((v,r)=>(v*(i-r)%p+p)%p,1);n+=!y?1:sq.has(y)?2:0;}let t=p+1-n;for(let l of ells){if(l===p||cert.some(x=>x.l===l))continue;let a=((t*t-4*p)%l+l)%l,sqL=new Set(Array.from({length:l},(_,i)=>i*i%l));if(!sqL.has(a))cert.push({l,p,n,t,a});}}return cert;}

function eligible(d,max){const h=[384,768,640,896,768,896],out=[];for(let a=-max;a<=max;a++)for(let b=-max;b<=max;b++)for(let c=-max;c<=max;c++){if(([a,b,c].find(x=>x)||0)<=0)continue;const co=[a*(a-b-c),b*(b-a-c),c*(c-a-b),a*b,a*c,b*c],lo=co.reduce((z,m,i)=>z+m*(3*h[i]+(m<0?30:-92)),0);if(lo<=1536*(d/2+5))out.push([a,b,c,lo]);}return out;}

function ratioSieve(p,allWords,baseWords){const sections=reducedSections(p,allWords),C=polynomialCurve(p),{add,sub,mul,sc,divide,gcd,D,P,Q,inv}=C;function monic(a){return sc(a,inv[a.at(-1)]);}function removeS(a){let x=a;while(x.length>1){const g=gcd(x,D);if(g.length<2)break;x=divide(x,g)[0];}return monic(x);}function lcm(a,b){return monic(mul(divide(a,gcd(a,b))[0],b));}
 const allowed=new Set(baseWords.map(w=>w.slice(0,3).join(',')));let rows=sections.map(r=>{const [n,d]=r.x,X=[n,sub(n,mul(P,d)),sub(n,mul(Q,d))],sl=X.map(a=>a.length-1);return{w:r.word,n,d,dd:removeS(d),L:X.map(removeS).reduce(lcm),mind:Math.min(...sl),h:Math.max(n.length,d.length)-1};}),orig=rows.filter(r=>r.h<=23&&allowed.has(r.w.slice(0,3).join(','))),dst=rows.filter(r=>r.h<=31),pairs=[];for(const o of orig)for(const d of dst){if(o.w.join(',')===d.w.join(','))continue;const delta=sub(mul(d.n,o.d),mul(o.n,d.d));if(!delta.length)throw Error('unexpected identical reduction');if(delta.length-1>o.mind+d.d.length-1)continue;const den=mul(o.L,d.dd);if(den.length>delta.length)continue;if(!divide(delta,den)[1].length)pairs.push([o.w,d.w]);}return{p,wordCount:allWords.length,originCount:orig.length,destinationCount:dst.length,pairs};}

function directRatio(prime,allWords,baseWords){const C=polynomialCurve(prime),{mul,sub,divide,sc,inv,gcd,D,P,Q}=C;function off(a){while(a.length>1){const g=gcd(D,a);if(g.length<2)break;a=divide(a,g)[0];}return a;}const bset=new Set(baseWords.map(w=>w.join(',')));let rows=reducedSections(prime,allWords).map(r=>{const [n,d]=r.x;return{w:r.word,n,d,den:off(d),h:Math.max(n.length,d.length)-1};}),o=rows.filter(z=>z.h<=23&&bset.has(z.w.join(','))),d=rows.filter(z=>z.h<=31),pairs=[];for(const z of o){const A=[z.n,sub(z.n,mul(P,z.d)),sub(z.n,mul(Q,z.d))],u=A.map(off);for(const q of d){if(z.w.join(',')===q.w.join(','))continue;const B=[q.n,sub(q.n,mul(P,q.d)),sub(q.n,mul(Q,q.d))];let ok=true;for(let i=0;i<3&&ok;i++){const top=mul(B[i],z.d);if(top.length>q.d.length+A[i].length-1){ok=false;continue;}const den=mul(q.den,u[i]);if(den.length>top.length||divide(top,den)[1].length)ok=false;}if(ok)pairs.push([z.w,q.w]);}}
 return{p:prime,wordCount:allWords.length,originCount:o.length,destinationCount:d.length,pairs};}
function words(degree){return eligible(degree,15).flatMap(w=>[0,1,2,3].map(t=>[...w.slice(0,3),t]));}
assert.deepEqual(localLogs(101),expected.logs);
assert.deepEqual(localLogs(expected.secondLogs.p),expected.secondLogs);
assert.ok(expected.logs.det && expected.secondLogs.det);
assert.deepEqual(isogenyAudit(),expected.isogenies);
assert.equal(expected.isogenies.length,11);
const origins=words(23),destinations=words(31);
assert.equal(origins.length,664);
assert.equal(destinations.length,916);
const primary=ratioSieve(101,destinations,origins);
const secondary=directRatio(103,destinations,origins);
assert.deepEqual(primary,expected.sieve101);
assert.deepEqual(secondary,expected.sieve103);
assert.deepEqual(primary.pairs,secondary.pairs);
console.log(JSON.stringify({contactDeterminants:[expected.logs.det,expected.secondLogs.det],signedAbscissae:[origins.length,destinations.length],survivingOrderedPairs:primary.pairs.length}));
