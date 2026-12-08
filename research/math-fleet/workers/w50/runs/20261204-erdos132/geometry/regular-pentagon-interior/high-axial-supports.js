'use strict';
function sharedConicRoots(K,F,ch){
 if(ch.line&&!K.X.some((x,i)=>!K.minus(K.times(ch.lineTop,K.Y[i]),K.times(ch.lineBottom,x)).some(Boolean)))throw Error('exceptional direction is not a pentagon axis');
 const pieces=[],seen=new Set();for(const test of ch.tests){if(!test.eq.length)throw Error('unresolved generic calibrated curve');let f=F.prim(K.norm(test.eq));if(f.length<2)continue;f=F.quo(f,F.gcd(f,f.slice(1).map((v,i)=>BigInt(i+1)*v)));const key=f.join(',');if(seen.has(key))continue;seen.add(key);
 for(let i=0;i<pieces.length&&f.length>1;i++){const g=pieces[i],d=F.gcd(g,f);if(d.length<=1)continue;f=F.quo(f,d);if(d.length!==g.length){pieces[i]=d;pieces.push(F.quo(g,d));}}if(f.length>1)pieces.push(f);}
 return pieces.map(f=>f.join(','));
}
module.exports={sharedConicRoots};
