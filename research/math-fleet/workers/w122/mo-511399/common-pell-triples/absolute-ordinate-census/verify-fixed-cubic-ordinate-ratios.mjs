import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function cubicRatioCandidates(s,t) {
  function gcd(n,d) { return d ? gcd(d,n%d) : (n<0n?-n:n); }
  const zero=[0n,1n],one=[1n,1n],R=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error('rational division by zero');const g=gcd(n,d)*(d<0n?-1n:1n);return[n/g,d/g]};
  const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]);
  const trim=p=>{while(p.length&&p.at(-1)[0]===0n)p.pop();return p},lin=(a,b)=>trim([R(a),R(b)]),C=n=>trim([R(n)]),scale=(p,a)=>trim(p.map(v=>mul(v,a)));
  function plus(p,q) {const z=[];for(let i=0;i<Math.max(p.length,q.length);i++)z.push(add(p[i]||zero,q[i]||zero));return trim(z)}
  const minus=(p,q)=>plus(p,scale(q,neg(one)));
  function times(p,q) {if(!p.length||!q.length)return [];const z=Array.from({length:p.length+q.length-1},()=>zero);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)z[i+j]=add(z[i+j],mul(p[i],q[j]));return trim(z)}
  function divide(p,q) {if(!q.length)throw Error('zero polynomial');p=p.slice();const out=[];while(p.length>=q.length){const i=p.length-q.length,h=div(p.at(-1),q.at(-1));out[i]=h;for(let j=0;j<q.length;j++)p[i+j]=sub(p[i+j],mul(h,q[j]));trim(p)}return [trim(Array.from(out,v=>v||zero)),p]}
  const exact=(p,q)=>{const [h,r]=divide(p,q);if(r.length)throw Error('non-exact quotient');return h};
  function monic(p){return p.length?scale(p,div(one,p.at(-1))):[]}
  function pgcd(p,q){while(q.length){const r=divide(p,q)[1];p=q;q=r}return monic(p)}
  function oddPart(p){const d=p.slice(1).map((z,i)=>mul(z,R(i+1)));let c=pgcd(p,d),w=monic(exact(p,c)),o=[p.at(-1)];for(let i=1;w.length>1;++i){const y=pgcd(w,c),f=exact(w,y);if(i%2)o=times(o,f);w=y;c=exact(c,y)}return o}
  const show=p=>p.map(([n,d])=>d===1n?String(n):String(n)+'/'+String(d)),order=(p,q)=>{const z=minus(p,q);return z.length?Number(z.at(-1)[0]>0n?1:-1):0},records=[];let tested=0,assignments=0;
  const p=BigInt(s)**2n,q=BigInt(t)**2n,alpha3=R(p**3n,q**3n);if(p<=q||gcd(p,q)!==1n)throw Error('shape must be a reduced increasing ratio'); 
  for(let d=1n;d<p-q;d++)for(let a=1n;a*d<p-q;a++){
    tested++;const U=lin(d,p),X=lin(0,q),D1=lin(q+a*d,a*p),D2=lin(1,a),D3=minus(U,X),F=scale(D1,R(q*q)),G=scale(D2,R(p**3n));
    const L=minus(times(F,times(U,U)),times(G,times(X,X))),B=scale(minus(times(G,X),times(F,U)),R(q)),K=scale(times(times(F,G),times(D3,D3)),R(q*q));
    if(L.length<2||pgcd(L,B).length!==1)throw Error('structural resultant');
    for(let j=0;j<=1;j++)for(let k=0;k<=2;k++){
      assignments++;let A=[one];if(j)A=times(A,D2);for(let l=0;l<k;l++)A=times(A,D3);
      const A0=divide(A,L)[1],B0=divide(B,L)[1],i=A0.findIndex(v=>v[0]!==0n);
      if(i<0||!B0[i]?.[0])continue;
      const P=scale(A,div(neg(B0[i]),A0[i])),nb=divide(plus(P,B),L);
      if(nb[1].length)continue;
      const Q=exact(K,P),nc=divide(plus(Q,B),L);if(nc[1].length)continue;
      let b=nb[0],c=nc[0];if(order(b,c)>0)[b,c]=[c,b];if(order(b,C(a))<=0||order(c,b)<=0)continue;
      const xx=lin(0,1),u=scale(U,R(1n,q)),at=z=>[C(a),b,c].reduce((prod,coef)=>times(prod,plus([one],times(coef,z))),[one]),Y=at(xx);
      if(minus(at(u),scale(Y,alpha3)).length)throw Error('original scale');
      const odd=oddPart(Y);records.push({a:String(a),d:String(d),b:show(b),c:show(c),odd:show(odd)});
    }
  }
  return {s,t,tested,assignments,candidates:records};
}
const ref=JSON.parse(readFileSync(new URL('./fixed-cubic-ordinate-ratios.json',import.meta.url),'utf8'));
const gcd=(a,b)=>b?gcd(b,a%b):a;
let counted=0,caps=0,checked=0,candidates=0,one=0,twovar=0;const stats={},per=[];
for(let s=2;s<=ref.max;s++)for(let t=1;t<s;t++)if(gcd(s,t)===1){
 const r=cubicRatioCandidates(s,t),row=[s,t,r.tested,r.assignments,0,0,{}];counted++;caps+=r.tested;checked+=r.assignments;candidates+=r.candidates.length;
 for(const w of r.candidates){const degree=w.odd.length-1;if(w.b.length===1){row[4]++;one++;assert.equal(w.b[0],String(2n*BigInt(w.a)));}else{row[5]++;twovar++;assert(degree>=3);assert.equal(3n*BigInt(w.a)*BigInt(w.d),BigInt(s*s-t*t));stats[degree]=(stats[degree]||0)+1;row[6][degree]=(row[6][degree]||0)+1;}}per.push(row);
}
assert.deepEqual({max:ref.max,counted,caps,checked,candidates,one,twovar,degree:stats,per},ref);
console.log(JSON.stringify({ratios:counted,assignments:checked,degree:stats}));
