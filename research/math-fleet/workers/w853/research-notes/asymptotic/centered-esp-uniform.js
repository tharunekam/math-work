'use strict';
const {cosines,sqrtFloor,sqrtCeil,ceil}=require('./centered-esp-angular');
const unit=1000000n, pi=3141592654n, piDen=1000000000n, points=384, offsets=192, argScale=256, radiusScale=100000;
function expUpper(p,q,scale) {
  if(p<0n || 6n*p>q)throw Error('exp upper domain');
  let term=scale,sum=scale;
  for(let i=1n;i<=12n;i++){term=ceil(term*p,q*i);sum+=term;}
  // For all terms after the twelfth, the first ratio is at most 1/78.
  return sum+ceil(term*p*78n,q*13n*77n);
}
function analyticTail(gamma){
  const sc=10n**12n,pLow=3141592653n;
  // I_{j+1/2} <= (2j+1)!! sqrt(pi (j+1)).
  const I=[1n,3n,15n,105n].map((d,j)=>d*sqrtCeil(pi*BigInt(j+1)*sc*sc,piDen));
  const R=sqrtFloor(gamma*512n*sc*sc,1n);
  const c3=ceil((120n*pi-298n*piDen)*sc,240n*piDen);
  const br=I[0]+ceil(I[1]*sc,6n*R)+ceil(3n*I[2]*sc*sc,40n*R*R)+ceil(c3*I[3]*sc*sc,R**3n);
  const exp=expUpper(1n,6144n,sc),sqrtPi=sqrtCeil(2n*pi*sc*sc,piDen*gamma);
  const upper=ceil(unit*4n*sqrtPi*exp*br*br*piDen**2n,sc**4n*pLow**2n);
  return {fromS:512,boundMillionths:Number(upper),radiusLowerTrillionths:String(R),momentUpperTrillionths:I.map(String)};
}
function verify(fullAmplitude=false,onCell=null,lastS=512) {
  if(!Number.isInteger(lastS)||lastS<1||lastS>512)throw Error("compact endpoint");
  const gamma=fullAmplitude?4n:2n;
  const sc=10n**12n,S=256,unitNum=Number(unit),ddiv=radiusScale*unitNum;
  const cs=cosines(),diff=new Uint32Array(points*offsets);
  for(let h=0;h<offsets;h++){
   const left=Math.floor(h*unitNum/offsets),right=Math.ceil((h+1)*unitNum/offsets);
   for(let t=0;t<points;t++)diff[h*points+t]=Math.max(0,left+cs[t+1][0],-right-cs[t][1]);
  }
  const A=BigInt(argScale),T=10n**25n, bound=2*(fullAmplitude?46:33)*argScale+2, f=new Uint32Array(bound);
  for(let j=0;j<bound;j++){
    const p=BigInt(j);let term=T,sum=T;
    for(let k=1n;k<=128n;k++){term=term*p/(A*k);sum+=term;}
    f[j]=Number(sqrtCeil((A+p)*T*unit*unit,A*sum));
  }
  const den=BigInt(points)*unit,prefBase=BigInt(S)*piDen;
  let worst=0n,where=null,boxes=0;
  const bands=[];
  for(let lo=S/2;lo<lastS*S;){
    const hi=Math.min(lastS*S,lo+Math.max(1,Math.floor(lo/128)));
    const R=Number(sqrtFloor(gamma*BigInt(lo)*BigInt(radiusScale)**2n,BigInt(S)));
    const prod=R*argScale;if(!Number.isSafeInteger(prod*2000004))throw Error('grid overflow');
    let best=0,at=0;
    for(let h=0;h<offsets;h++){
      let sum=0;
      for(let t=h*points;t<(h+1)*points;t++){
        const x=prod*diff[t];let j=Math.floor(x/ddiv);
        if(j*ddiv>x)j--;if((j+1)*ddiv<=x)j++;
        if(j<0||j>=bound)throw Error('argument grid');sum+=f[j];
      }
      if(sum>best){best=sum;at=h;}
    }
    if(onCell)onCell(lo,hi,best,S);
    const pref=sqrtCeil(2n*pi*BigInt(hi)*sc*sc,prefBase);
    const exp=expUpper(BigInt(S),12n*BigInt(lo),sc);
    const z=ceil(unit*pref*exp*BigInt(best)**2n,den**2n*sc**2n);
    if(z>worst){worst=z;where={sRangeNumerators:[lo,hi],denominator:S,offsetIndex:at};}
    if(!bands.length||hi>bands[bands.length-1].through*S)bands.push({through:Math.max(1,2**Math.ceil(Math.log2(hi/S))),maxMillionths:0});
    bands[bands.length-1].maxMillionths=Math.max(bands[bands.length-1].maxMillionths,Number(z));
    boxes++;lo=hi;
  }
  const tail=analyticTail(gamma);
  return {boundMillionths:Math.max(Number(worst),tail.boundMillionths),finiteBoundMillionths:Number(worst),maximizingCell:where,sBoxes:boxes,angleCells:points,offsetCells:offsets,argumentDenominator:argScale,bands,tail};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));
