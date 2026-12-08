'use strict';
const B=require('./observer-bank.js'),R=require('./double-real.js'),{finiteFieldOfSteps}=require('../six-higher-model-three-number-field.js');
const {int,plus,times,over}=require('../six-higher-model-nine-real-census.js'),zero=I=>I[0]<=0n&&I[1]>=0n,scale=(I,k)=>k>0n?[I[0]*k,I[1]*k]:[I[1]*k,I[0]*k];
function evaluator(u,v){
 const a=u.p.at(-1),d=u.p.length-1,initial=u.p.map((t,i)=>i===d?1n:t*a**BigInt(d-1-i)),A=scale(u.I,a),V=v.I,cache=new Map();let f=initial,N=finiteFieldOfSteps(f,a),G=N.cast(v.p.map(t=>[t]));
 const pol=(p,I)=>p.reduceRight((z,c)=>plus(times(z,I),int(c)),int(0)),val=M=>M.reduceRight((z,t)=>plus(times(z,V),pol(t,A)),int(0));
 function check(p){if(!p.length)return true;const key=p.join();if(cache.has(key))return cache.get(key);if(!zero(R.at(p,u.I,V))){cache.set(key,false);return false;}
  for(;;)try{const Q=N.cast(B.decode(p));if(!Q.length){cache.set(key,true);return true;}
   const g=N.gcd(G,Q);if(g.length<2){cache.set(key,false);return false;}if(g.length===G.length){cache.set(key,true);return true;}
   const h=N.div(G,g),x=zero(val(g)),y=zero(val(h));if(x===y)throw Error('unresolved real factor sign');cache.set(key,x);return x;
  }catch(e){if(!e.factor)throw e;const g=e.factor,h=B.P.divZ(f,g);if(!h||g.length<2||h.length<2)throw e;const x=zero(pol(g,A)),y=zero(pol(h,A));if(x===y)throw Error('unresolved base field factor');f=x?g:h;N=finiteFieldOfSteps(f,a);G=N.cast(v.p.map(t=>[t]));}
 }
 return check;
}
module.exports={evaluator};