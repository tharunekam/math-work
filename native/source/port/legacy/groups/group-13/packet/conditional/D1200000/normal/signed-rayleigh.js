'use strict';
function attach(source,data){
 const first='const evenCap=',last='const eig=spectralTrial(N,high,vmin,vmax,deltaSq,splus,sminus,signedOp,evenCap);';
 if(source.split(first).length!==2||source.split(last).length!==2)throw Error('sector attachment');
 const split=source.indexOf(first),end=source.indexOf(';',split);
 const verify=`
 function signedTrial48(z,even){
   const p=k=>q(z[k],1000000000000),lambda=even?q(57,250):q(1,2),rootY=sqrtup(deltaSq);
   const err=add(mul(p('xResidual'),rootY),add(mul(p('xMax'),deltaSq,add(1,rawF)),mul(rootY,min(p('H'),add(mul(p('xMax'),p('Eone')),p('Ex'))))));
   const center=even?div(power(add(p('sumU'),div(mul(sqrtup(p('normHi')),rootY),vmin)),2),N):q(0);
   let headL=p('headLo'),headH=p('headHi');
   for(const [sign,t,g,M]of z.rays){if(g<0&&!Number.isSafeInteger(globalThis.rawLimit48))continue;const cap=sub(sub(q(M,1000000000000),mul(q(t,10000),t<0?varianceHigh:varianceLow)),mul(q(g,10000),g<0?q(globalThis.rawLimit48,1000000):rawGain));if(sign===1)headL=max(headL,sub(p('baseLo'),cap));else headH=min(headH,add(p('baseHi'),cap));}
   const rem=mul(lambda,power(p('uMax'),2),deltaSq,div(add(1,mul(2,vmin)),power(vmin,2)));
   const dl=sub(div(p('normLo'),power(vmax,2)),center),dh=div(p('normHi'),power(vmin,2));
   if(!le(q(1,1000000),dl))return {low:q(0),upper:null};
   const shift=mul(2,lambda,err),al=sub(headL,add(shift,rem)),ah=add(headH,add(shift,mul(add(1,lambda),center)));
   const low=down(add(lambda,min(div(al,dl),div(al,dh)))),upper=up(add(lambda,max(div(ah,dl),div(ah,dh))));
   const residual=add(mul(vmax,add(p('uResidual'),p('Eu'))),mul(lambda,add(1,div(1,vmin)),p('uMax'),rootY));
   const rest=mul(power(vmax,2),add(even?q(1,20):q(1,10),rawF));
   const temple=le(q(1,1000000),sub(low,rest))?up(add(upper,div(power(residual,2),mul(dl,sub(low,rest))))):null;return {low,upper:temple};
 }
 `;
 const both='const eTrial=signedTrial48('+JSON.stringify(data.even)+',true),aTrial=signedTrial48('+JSON.stringify(data.odd)+',false);if(eTrial.upper)evenCap=min(evenCap,max(eTrial.upper,add(signedOp,varV)));';
 let s=source.slice(0,split)+verify+source.slice(split,end+1).replace(first,'let evenCap=')+both+source.slice(end+1);
 return s.replace(last,last.replace('const eig=','const initialEig=')+'const trialMax48=aTrial.upper?max(aTrial.upper,evenCap,add(signedOp,varV)):null;const eig={...initialEig,low:max(initialEig.low,aTrial.low),high:initialEig.high&&trialMax48?min(initialEig.high,trialMax48):(initialEig.high||trialMax48)};');
}
module.exports={attach};
