"use strict";
const seed=6436192291589181796640891787359452103318070952843466071083277647293742504000n;
const lifted=new Set([2,3,5,7,11,13,19,23,29]);
function modPow(x,e,m){let r=1n%m;while(e>0n){if(e%2n)r=r*x%m;x=x*x%m;e/=2n;}return r;}
function jacobi(x,m){x%=m;let sign=1;while(x>0n){
 while(x%2n===0n){x/=2n;if(m%8n===3n||m%8n===5n)sign=-sign;}
 if(x%4n===3n&&m%4n===3n)sign=-sign;
 [x,m]=[m%x,x];
}return m===1n?sign:0;}
function verify(rows){
 let checks=0;
 for(const z of rows){
  const q=BigInt(z.ell),H=(3n**q+1n)/4n,L=BigInt(z.orderMultiple);
  if(seed%q||String(H)!==z.H||modPow(2n,L,H)!==1n)throw Error("period for "+q);
  let M=L,alpha=0;while(M%q===0n){M/=q;alpha++;}
  if(String(M)!==z.coprimePart||z.initial!==Math.max(1,alpha)||!Number.isSafeInteger(z.stride)||z.stride<1)throw Error("valuation of modulus");
  let correction=modPow(q,BigInt(z.stride),M);
  for(const [v,e] of Object.entries(z.inversePower)){
   if(!lifted.has(Number(v))||BigInt(e)<0n)throw Error("uncertified correction exponent");
   correction=correction*modPow(BigInt(v),BigInt(e),M)%M;
  }
  if(correction!==1n%M)throw Error("incorrect smooth correction");
  if(z.representatives.length!==z.initial+z.stride-1)throw Error("missing initial/periodic exponent");
  for(let j=0;j<z.representatives.length;j++){
   const reps=z.representatives[j],power=modPow(q,BigInt(j+1),L);
   if(reps.length!==Number(q)-1)throw Error("residues");
   for(let i=0;i<reps.length;i++){
    const k=BigInt(reps[i]);
    if(k<=0n||seed%k||k%q!==BigInt(i+1))throw Error("invalid guaranteed divisor");
    const x=modPow(2n,power*k%L,H);
    const sign=(H%4n===1n?1:-1)*jacobi(x+3n,H);
    if(sign!==-1)throw Error("Jacobi sign");
    checks++;
   }
  }
 }
 return {testedPrimes:rows.map(z=>z.ell),jacobiRepresentatives:checks,originalRootVerdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(require("./multipliers.json")),null,2));
