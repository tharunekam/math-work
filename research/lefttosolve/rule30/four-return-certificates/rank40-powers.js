'use strict';
// All densities are among the positive integer bases a of the power a^d.
function valuation(n){ let j=0; while(n%2n===0n&&n!==0n){n/=2n;j++;} return j; }
function powerAudit(input) {
  const rank=input.results.find(r=>r.rank===40), S=rank.residues.map(BigInt);
  if(S.length!==28||!S.includes(0n))throw Error('missing rank-40 screen');
  const oddRecords=[40,42,46,49,53,55,56,57];
  const groups=[];
  for(const z of S){
    if(!z)continue;
    const t=valuation(z);
    if(!groups[t])groups[t]=[];
    groups[t].push(Number(z>>BigInt(t)));
  }
  const squareEligible=S.filter(z=>{
    if(!z)return true;
    const t=valuation(z);
    if(!(t%2))return false;
    const width=Math.min(3,40-t);
    return ((z>>BigInt(t))%(1n<<BigInt(width)))===1n;
  }).map(Number);
  if(squareEligible.length!==1||squareEligible[0]!==0)throw Error('nonzero square class');
  const density=degree=>{
    const d=valuation(BigInt(degree)), end=Math.ceil(59/degree);
    let units=0n,denom=100;
    const strata=[];
    for(let k=Math.ceil(42/degree);k<end;k++){
      const t=degree*k-1, fixedThrough=t+d+1;
      const zeroBranch=oddRecords.includes(t);
      const freeConstrained=oddRecords.filter(r=>r>fixedThrough).length;
      const exp=k+1+freeConstrained;
      if(!zeroBranch)units+=1n<<BigInt(denom-exp);
      strata.push({valuation_of_base:k,valuation_of_half_size:t,excluded_by_odd_record:zeroBranch,independent_constraints:freeConstrained});
    }
    units+=1n<<BigInt(denom-end);
    while(denom>0&&units%2n===0n){units/=2n;denom--;}
    return {degree,divisibility_of_base:Math.ceil(42/degree),density_numerator:Number(units),density_denominator_power:denom,strata,unrestricted_tail_valuation:end};
  };
  // Verify on all low-width unit groups the image and equal fibres for real powers.
  let unitTests=0;
  for(let d=2;d<=32;d+=2)for(let bits=1;bits<=12;bits++){
    const mod=1n<<BigInt(bits), low=1n<<BigInt(Math.min(bits,valuation(BigInt(d))+2));
    const counts=new Map();
    for(let x=1n;x<mod;x+=2n){let y=(x**BigInt(d))%mod; counts.set(y,(counts.get(y)||0)+1);}
    for(let y=1n;y<mod;y+=2n){
      if((counts.get(y)||0)!==(y%low===1n?Number(low/2n):0))throw Error('unit group image');
      unitTests++;
    }
  }
  return {valuation_groups:Object.fromEntries(groups.flatMap((u,i)=>u?[[i,u]]:[])),square_eligible:squareEligible,
    positive_square_minimum:String(1n<<42n),unit_residue_tests:unitTests,even_powers:[2,4,6,8,10,12,16,24,32].map(density)};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs');
  console.log(JSON.stringify(powerAudit(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
}
