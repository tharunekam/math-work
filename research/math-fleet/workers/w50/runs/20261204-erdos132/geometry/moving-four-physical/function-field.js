'use strict';
const {algebra}=require('../rigid-three-physical/seven-prime.js');
function functionField(h,sample){
 const P=algebra(h),{F:constant,O,Z,plus,minus,times,sc,gcd,quotient,key}=P;
 const rationals=new Map(),ops=new Map(),tests=new Map(),poles=new Map();
 function create(n,d,normalize=true){
  n=n.slice();d=d.slice();while(n.length&&P.zero(n.at(-1)))n.pop();while(d.length&&P.zero(d.at(-1)))d.pop();if(!d.length)throw Error('zero function denominator');
  if(!n.length)d=[O];else if(normalize&&d.length>1){
   const g=gcd(n,d);if(g.length>1){n=quotient(n,g)[0];d=quotient(d,g)[0];}
  }
  const iv=P.div(O,d.at(-1));n=sc(iv,n);d=sc(iv,d);const code=key(n)+' / '+key(d);
  if(!rationals.has(code))rationals.set(code,{n,d,id:rationals.size,toJSON(){return code;}});
  if(d.length>1)poles.set(key(d),d);return rationals.get(code);
 }
 const F=(a,b=0,d=1)=>create([constant(a,b,d)],[O]),one=F(1),zeroV=F(0),t=create([Z,O],[O]);
 function binary(a,b,tag,fn,comm=false){if(comm&&a.id>b.id)[a,b]=[b,a];const id=tag+' '+a.id+' '+b.id;
  if(!ops.has(id))ops.set(id,fn(a,b));return ops.get(id);}
 const add=(a,b)=>!a.n.length?b:!b.n.length?a:binary(a,b,'+', (a,b)=>create(plus(times(a.n,b.d),times(b.n,a.d)),times(a.d,b.d)),true);
 const sub=(a,b)=>a.id===b.id?zeroV:!b.n.length?a:binary(a,b,'-',(a,b)=>create(minus(times(a.n,b.d),times(b.n,a.d)),times(a.d,b.d)));
 const mul=(a,b)=>!a.n.length||!b.n.length?zeroV:a===one?b:b===one?a:binary(a,b,'*',(a,b)=>create(times(a.n,b.n),times(a.d,b.d)),true);
 const div=(a,b)=>{if(!b.n.length)throw Error('zero function divisor');if(b.n.length>1)tests.set(key(b.n),b.n);
  return !a.n.length?zeroV:a===b?one:b===one?a:binary(a,b,'/',(a,b)=>create(times(a.n,b.d),times(a.d,b.n)));};
 const zero=a=>{if(a.n.length>1)tests.set(key(a.n),a.n);return !a.n.length;};
 const powers=new Map([[0,one],[1,t]]);function tp(n){if(!powers.has(n))powers.set(n,n<0?div(one,tp(-n)):mul(t,tp(n-1)));return powers.get(n);}
 const evCache=new Map();
 function specialize(a,w,p,mod,inv){
  const id=p+' '+w+' '+sample.t+' '+a.id;if(evCache.has(id))return evCache.get(id);
  const val=f=>f.slice().reverse().reduce((v,c)=>mod(v*sample.t+P.specialize(c,w,p,mod,inv)),0);
  const z=mod(val(a.n)*inv(val(a.d)));evCache.set(id,z);return z;
 }
 return {h,P,F,add,sub,mul,div,zero,tp,tests,poles,specialize,create,elementCount:()=>rationals.size};
}
module.exports={functionField};
