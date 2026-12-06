"use strict";
function modpow(a,e,m){let z=1n;while(e){if(e&1n)z=z*a%m;a=a*a%m;e>>=1n;}return z;}
function prime(q){if(q<2)return false;for(let i=2;i*i<=q;i++)if(q%i===0)return false;return true;}
function jacobi(a,b){
 if(b<=0n||b%2n===0n)throw Error("odd modulus");
 let sign=1;for(a=(a%b+b)%b;a;){while(a%2n===0n){a/=2n;if(b%8n===3n||b%8n===5n)sign=-sign;}
 if(a%4n===3n&&b%4n===3n)sign=-sign;[a,b]=[b%a,a];}
 return b===1n?sign:0;
}
function verify(packet){
 let M=1n,classes=0,probes=new Set(),bases=new Set();
 for(const s of packet.steps){
  if(String(M)!==s.before||s.period%s.gain||s.gain<=1)throw Error("step identity");
  const F=s.period,allowed=Array(F).fill(true);
  for(const q of s.primes){
   if(!prime(q)||q===2||q===3)throw Error("test prime");
   probes.add(q);bases.add(q%8===3||q%8===5?q:3*q);
   const P=BigInt(q),g=modpow(2n,M,P);
   if(modpow(g,BigInt(F),P)!==1n)throw Error("residue period");
   if(q*q>Number.MAX_SAFE_INTEGER)throw Error("square table precision");
   const qr=new Uint8Array(q);for(let v=1;v<q;v++)qr[v*v%q]=1;
   let x=1n;for(let b=0;b<F;b++){if(!qr[Number((3n*x+1n)%P)])allowed[b]=false;x=x*g%P;}
  }
  const residual=allowed.flatMap((ok,i)=>ok?[i]:[]);
  if(String(residual)!==String(s.allowed)||residual.some(i=>i%s.gain))throw Error("residual classes");
  classes+=F;M*=BigInt(s.gain);
 }
 if(String(M)!==packet.modulus)throw Error("modulus");
 const lifted=[];
 for(const ell of [3,7,11,19,23]){
  const l=BigInt(ell),H=(3n**l+1n)/4n;
  if(H%4n!==3n||!prime(ell)||ell%4!==3)throw Error("reciprocity sign");
  for(let h=1n;h<l;h++)if(M%h||M/h<3n||modpow(2n,M/h,H)!==1n)throw Error("lifting seed");
  lifted.push({prime:ell,resultant:String(H),checkedDivisors:ell-1});
 }
 const samples=[];
 for(const ell of [3,7,11,19,23]){
  const H=(3n**BigInt(ell)+1n)/4n;
  for(let m=3;m<=2000;m++){
   if(modpow(2n,BigInt(m),H)!==1n)continue;
   const X=2n**BigInt(m),T=(X**BigInt(ell)-1n)/(X-1n);
   // X+3 and X times (1+3/X) agree modulo T.
   if(jacobi(X,T)!==1||jacobi(X+3n,T)!==-1||jacobi(H,X+3n)!==-1)throw Error("Jacobi identity");
   samples.push([ell,m]);break;
  }
 }
 return {modulus:String(M),steps:packet.steps.length,classes,distinctTestPrimes:probes.size,largestTestPrime:Math.max(...probes),distinctSignedBases:bases.size,largestPositiveBase:Math.max(...bases),unboundedValuations:lifted,directJacobiExamples:samples,originalRootVerdict:null};
}
module.exports={verify,modpow,jacobi};
if(require.main===module)console.log(JSON.stringify(verify(require("./certificate.json")),null,2));
