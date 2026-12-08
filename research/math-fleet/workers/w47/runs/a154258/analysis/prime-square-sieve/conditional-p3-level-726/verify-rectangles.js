function certificate(){
  const S=10n**18n,N=100000n;
  function bounds(n,d){
    // log(n/d), n>=d. Integrate 1/t over [1,n/d] by left/right rectangles.
    if(n<d)throw Error("domain");
    let lo=0n,hi=0n;
    const k=n-d,base=d*N;
    for(let i=0n;i<N;i++){
      const den=base+k*i, den2=den+k;
      lo+=S*k/den2;
      hi+=(S*k+den-1n)/den;
    }
    return [lo,hi];
  }
  function ceil(n,d){if(n<0n||d<=0n)throw Error("positive ceil domain");return (n+d-1n)/d}
  const [_,l1]=bounds(43n,34n),[__,l2]=bounds(140n,43n),[l3]=bounds(102n,5n),[l4]=bounds(3n,1n);
  // d-a = 9/200; divided by b = 9/140.
  // a/A=34/145, a*(1/A-1/b)=-17/2030.
  const iUpper=ceil(l1,3n)-9n*S/(420n)+ceil(34n*l2,145n)-17n*l3/2030n;
  const fLower=l4/4n,eta=S/4000n;
  // 2.0001/b -1 = 13001/7000.
  const upper=ceil(13001n*S,7000n)+ceil(S*(iUpper+eta),fLower-eta);
  if(upper>=299n*S/100n)throw Error("threshold");
  return {method:"integer outward rectangles of 1/t",subintervals_per_log:Number(N),log_integrations:4,scale:S.toString(),I_upper_scaled:iUpper.toString(),f_lower_scaled:fLower.toString(),threshold_upper_scaled:upper.toString(),strict_pass:true};
}
console.log(JSON.stringify(certificate(),null,2));
