'use strict';
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function frac(a,b){const d=gcd(a,b);return [a/d,b/d];}
function verify(){
 const n=30n,d=43n,[p,q]=frac(2n*n*(d-n),d*d+n*n),steps=[];
 // For independent ratios uniform on [0,1], an accepted ratio contributes
 // integral_rho^1 u du; the stopping step contributes probability rho.
 const aa=d*d-n*n,bb=2n*d*d;
 for(let k=1;k<=12;k++){
  const K=BigInt(k),ak=aa**K,bk=bb**K,[a,b]=frac(ak,bk);
  const [ca,cb]=frac((d-n)**K,d**K);
  steps.push({k,survival:[String(ca),String(cb)],expectedExponentAtSlot:[String(a),String(b)]});
 }
 if(p!==780n||q!==2749n)throw Error('entropy coefficient');
 if((p+q)*d*(bb-aa)!==(d+n)*aa*q+n*(bb-aa)*q)throw Error('stopped expectation');
 return {primeThreshold:[String(n),String(d)],entropyIncrement:[String(p),String(q)],firstTwelveSteps:steps};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));
