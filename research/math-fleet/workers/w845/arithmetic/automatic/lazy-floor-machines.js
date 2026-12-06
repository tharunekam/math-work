'use strict';
const {finite,periodic}=require('./sparse-equality.js');
const {ordinary}=require('./floor-lift.js');
// Convert a signed digit machine into an ordinary finite-output machine.
function signedCopies(m){
 return {start:2*m.start,value:q=>(q%2?-1:1)*m.value(Math.floor(q/2)),
   step(q,d){const [s,w]=m.step(Math.floor(q/2),d);return [2*s+((q%2)^+(w<0)),1];}};
}
function combine(base,ms,op){
 const a=ms.map(signedCopies);
 return finite(base,a.map(m=>m.start),s=>s.join(','),s=>op(s.map((q,i)=>a[i].value(q))),
   (s,d)=>[s.map((q,i)=>a[i].step(q,d)[0]),1]);
}
function floor(base,m,k){
 const a=signedCopies(m);
 return finite(base,Array(k).fill(a.start),s=>s.join(','),v=>a.value(v[0]),
   (v,d)=>[v.map((_,r)=>{const j=base*r+d;return a.step(v[j%k],Math.floor(j/k))[0];}),1]);
}
function shift(base,m,h){
 const a=signedCopies(m);
 return finite(base,[a.start,h],s=>s.join(','),([q,s])=>s?1:a.value(q),
   ([q,s],d)=>{const r=((d-s)%base+base)%base;return [[a.step(q,r)[0],(s-d+r)/base],1];});
}
function input(base,eight,sign){
 if(eight.length!==8)throw Error('eight input rows required');
 const {parity,baseline,taps}=ordinary(),p=periodic(base,parity);
 const masked=combine(base,[p,sign],([par,s])=>par?s:1);
 const term=combine(base,[p,sign],([par,s])=>par*s);
 const b=periodic(base,baseline.map(x=>1-2*x));
 const first=combine(base,[b,...taps.map(d=>shift(base,masked,d)),
   ...eight.map((m,k)=>floor(base,m,k+2))],a=>a.reduce((x,y)=>x*y,1));
 return {rows:[first,...eight],target:term};
}
function evaluate(m,base,index){
 let q=m.start,w=1;
 for(let n=index;n>0;n=Math.floor(n/base)){
   const [s,z]=m.step(q,n%base);q=s;w*=z;
 }
 return w*m.value(q);
}
module.exports={signedCopies,combine,floor,shift,input,evaluate};
