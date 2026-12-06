'use strict';
function verifyContactBounds() {
  const H=[0,12,28,32,46];
  let state=671929;
  const random=n=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return Math.floor(state/4294967296*n);};
  const valuation=n=>{if(n<0n)n=-n;let v=0;while(!(n&1n)){n>>=1n;v++;}return v;};
  function floorCeil(a,b){return Math.floor((a+b-1)/b);}
  function moment(marks,d,D) {
    const Q=Array(D+1).fill(0n);
    for(let bits=0;bits<2**marks.length;bits++) {
      let g=0,e=0,n=0,scalar=1n;
      for(let i=0;i<marks.length;i++)if(bits&(1<<i)) {
        g+=marks[i][0];e+=marks[i][1];scalar*=BigInt(d+n++);
      }
      if(g<=D)Q[g]+=scalar<<BigInt(e);
    }
    return Q;
  }
  const rows=[];
  for(let r=1;r<=4;r++) {
    let total=0,maxObserved=0,sharp=0;
    for(let i=0;i<300;i++){
      const speeds=new Set();while(speeds.size<r)speeds.add(1+random(20));
      const ss=[...speeds].sort((x,y)=>x-y),D=4*ss[r-1],num=random(10),den=1+random(6);
      const mv=[[],[]],residuals=[];
      // Empty actual fixed bases automatically satisfy the degree-zero equation.
      for(const s of ss){
        const used=[new Set(),new Set()],v=floorCeil(num*s,den);
        for(let side=0;side<2;side++) {
          const count=1+random(2);while(used[side].size<count)used[side].add(v+random(6));
          for(const e of used[side])mv[side].push([s,e]);
        }
        residuals.push(Math.min(...used[0],...used[1])*den-num*s);
      }
      const C=floorCeil(Math.max(...residuals),den),O=moment(mv[0],1,D),B=moment(mv[1],3,D);
      let best=Infinity;
      for(let g=1;g<=D;g++)if(O[g]!==B[g])best=Math.min(best,valuation(O[g]-B[g])-floorCeil(num*g,den));
      const cap=4*C+H[r];
      if(best<0||best>=cap)throw Error('subgroup bound');
      if(Math.min(...residuals)===0) {
        const sharpCap=r===1?12:Math.max(4*C+H[r-1],H[r],2*C+2);
        if(best>=sharpCap)throw Error('contact bound');
        sharp++;
      }
      total++;maxObserved=Math.max(maxObserved,best);
    }
    rows.push({classes:r,examples:total,contactProfiles:sharp,maxFirstFailingValuation:maxObserved});
  }
  const residualSequence=[0,11];
  for(let r=2;r<=4;r++) {
    const C=residualSequence[r-1];
    residualSequence.push(Math.max(4*C+H[r-1],H[r],2*C+2));
  }
  if(residualSequence.join()!=='0,11,56,252,1040')throw Error('recursion');
  let f=1n;const factorials=[];
  for(let n=1;n<=16;n++){f*=BigInt(n);factorials.push(valuation(f));}
  if(factorials[14]!==11||factorials[15]!==15)throw Error('factorial threshold');
  return {rows,precisionCeilings:H.slice(1),velocityFactors:[1,4,16,64,256],residualSequence,factorialValuations1Through16:factorials};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verifyContactBounds(),null,2));
