// Reproduce with a JavaScript runtime supporting BigInt.
// Toy check only: not a width19 endpoint, theorem or independent review.
function audit() {
 const fail=(condition,message)=>{if(!condition)throw Error(message)};
 const A=2n**10n*3n**6n, Q=210n, D=30n, B=A*Q**D, U=2000, L=3;
 const val=(n,p)=>{let e=0;while(n%p===0n){n/=p;e++}return e};
 const carry=(n,p)=>{let x=n,y=2n*n,s=0n;while(y>0n){x/=p;y/=p;s+=y-2n*x}return Number(s)};
 const out=[];
 for(const pp of [11,13,17,19]){
  const p=BigInt(pp);
  let pk=pp,k=1;while(pk*pp<=U){pk*=pp;k++;}
  const mod=BigInt(pk), roots=new Map();
  for(let u=0;u<pk;u++){
   const r=Number((B*BigInt(u)**D-1n+mod)%mod);
   if((r+1)%pp===0)continue;
   roots.set(r,(roots.get(r)||0)+1);
  }
  let maxFiber=0;for(const x of roots.values()){maxFiber=Math.max(x,maxFiber);fail(x<=Number(D),"unit fiber");}
  let bad=0,divisible=0,transfer=0,highCount=0;
  for(let u=1;u<=U;u++){
   const N=B*BigInt(u)**D-1n, C=carry(N,p);
   let e=0;
   for(let j=0;j<L;j++){let m=N-BigInt(j);let v=val(m,p);if(v>0){divisible++;e+=v;fail(C===carry(m,p),"shift transfer");transfer++;}}
   if(e>C){
    bad++;
    if(e<k){let x=N/p**BigInt(e),H=0;for(let j=e;j<k;j++){if(2n*(x%p)>=p)H++;x/=p;}fail(H<e,"high block failure cover");highCount++;}
   }
  }
  const lhs=BigInt(bad)*p*5n**BigInt(k),rhs=13n*D*BigInt(L)*BigInt(U)*4n**BigInt(k);
  fail(lhs<=rhs,"exact numerical bound");
  out.push({prime:pp,k,modulus:pk,unit_target_fibers:roots.size,max_fiber:maxFiber,divisible_parameters:divisible,actual_bad_parameters:bad,shift_transfer_checks:transfer,low_valuation_failure_cover_checks:highCount,bound_lhs:lhs.toString(),bound_rhs:rhs.toString()});
 }
 return {scope:"author-run toy width3; D30; no independent review or Lean check",parameter_count:U,checks:out};
}
