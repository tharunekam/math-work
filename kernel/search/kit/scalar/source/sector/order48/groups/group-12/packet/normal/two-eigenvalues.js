'use strict';
function medium(source){
 const hook='const eig={...initialEig,',call=',evenCap,antiLow,rowSquare)',six='const sixthUpper=min(mul(F2,power(eta,4)),add(power(eta,6),mul(restSquare,power(xiSound,4))));';
 if(source.split(hook).length!==2||source.split(call).length!==2||source.split(six).length!==2)throw Error('two-sector spectral hooks');
 const h='const third48=max(add(mul(q(74,1000),power(vmax,2)),signedOp),add(varV,signedOp));';
 return source.replace(hook,h+hook).replace(call,',evenCap,antiLow,rowSquare,eTrial.low,third48)').replace(six,six.replace('const sixthUpper=','const sixthOld=')+'const sixthUpper=le(q(1,1000000),eTrial.low)?min(sixthOld,add(power(eta,6),add(power(evenCap,6),mul(max(0,sub(restSquare,power(eTrial.low,2))),power(third48,4))))):sixthOld;');
}
function tail(source){
 const a='evenOp,antiLow,rowSquare){',b='let a=W,b=W,e=W,m=W;',c='a=mup(a,hi);m=mup(m,mark);',d='moment[j]=base+mup(mup(m-W,markedSq),e);',e='const evenSq=rem<mup(evenTrace,evenHigh)?rem:mup(evenTrace,evenHigh);';
 for(const key of [a,b,c,d,e])if(source.split(key).length!==2)throw Error('two-sector angular hook '+key);
 return source.replace(a,'evenOp,antiLow,rowSquare,evenLow,thirdCap){').replace(e,e+'const enabled=le(q(1,1000000),evenLow)&&le(q(1,1000000),leading),re3=convert(max(0,sub(remainder,power(evenLow,2)))),op3=convert(thirdCap),minI=(u,v)=>u<v?u:v;').replace(b,b+'let ev=W,t3=W;').replace(c,c+'ev=mup(ev,evenHigh);').replace(d,'const markPower=mup(markedSq,e),last=mup(re3,t3),baseJ=enabled?minI(base,a+ev+last):base,markJ=enabled?minI(markPower,(allRest?ev:0n)+last):markPower;moment[j]=baseJ+mup(m-W,markJ);t3=mup(t3,op3);');
}
module.exports={medium,tail};
