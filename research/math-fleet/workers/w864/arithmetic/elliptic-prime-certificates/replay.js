'use strict';
const {verifyEcpp}=require('../verify-ecpp');
const {check}=require('../verify-norm-search');
const {screen}=require('../verify-five-multiplier');
const certificates=require('./certificates.json');
const five=require('../odd-multiplier-625.json');
const original=require('../inverse-200-350.json');

function replay(){
  const revive=x=>Array.isArray(x)?x.map(revive):BigInt(x);
  const leaf=n=>{
    if(n<2n||n>=100000000n)return false;
    for(let k=2n;k*k<=n;k++)if(n%k===0n)return false;
    return true;
  };
  const proofs={};
  for(const [n,raw] of Object.entries(certificates)) proofs[n]=verifyEcpp(BigInt(n),revive(raw),leaf);
  const factors=five.factors.map(f=>BigInt(f.factor));
  if(factors.some(p=>!proofs[String(p)])||2n*factors.reduce((p,q)=>p*q,1n)!==3n**625n-1n)throw Error('complete factorization of 3^625−1');
  const eligible=factors.filter(p=>p%24n===1n), member=screen();
  if(eligible.length!==1||eligible[0]!==BigInt(member.D))throw Error('eligible odd prime');
  const packet=JSON.parse(JSON.stringify(original));
  const additions=packet.orders.filter(x=>!x.complete).map(x=>x.d);
  packet.orders.forEach(x=>{x.complete=true;});
  const orders=check(packet,p=>Object.hasOwn(proofs,String(p)));
  if(orders.completeOrders!==200||orders.witnesses.length)throw Error('order exclusion');
  return {primeCertificates:proofs,ellipticCurveSteps:Object.values(proofs).reduce((a,x)=>a+x.steps,0),
    distinctPrimeRoots:Object.keys(proofs).length,maximumDecimalDigits:Math.max(...Object.keys(proofs).map(x=>x.length)),
    factorization625:{factorsWithMultiplicity:factors.length,eligiblePrimes:eligible.map(String),member},
    additionalOrders:additions,orderAndCofactorReplay:orders,rootLeanVerdict:null};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay(),null,2));
