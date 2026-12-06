/** Verify both all-order matching bounds from the earlier single-zero disk theorem. */
function certify(k, strictIncrease=false) {
  if (!Number.isInteger(k) || k<3 || k>20) throw Error("Prior single-zero disk covers exactly ranks 3–20");
  const gcd = (x,y) => y ? gcd(y,x%y) : x;
  const d = k*(k-1)/2, degree=d+2;
  let L=1n;
  for(let i=1n; i<=BigInt(k); ++i) L=L*i/gcd(L,i);
  // L^i clears row denominators. B^p clears powers of the series variable.
  const B=L*L, row=()=>Array(degree+1).fill(0n);
  let prev=[row()]; prev[0][0]=1n;
  const poles=[];
  for(let i=1; i<=k; ++i) {
    const next=Array.from({length:i+1},row);
    for(let j=0;j<=i;++j) {
      const a=j<i ? B*BigInt(k*(i-j))/BigInt((k-j)*i) : 0n;
      const c=B*BigInt(k*(i-j+1))/BigInt(i);
      if(j<i) poles.push(a);
      for(let p=0;p<=degree;++p) {
        let v=0n;
        if(j<i) v+=(L/BigInt(k-j))*prev[j][p];
        if(j>0) v+=L*prev[j-1][p];
        if(j>0 && p>0) v+=c*next[j-1][p-1];
        if(p>0) v+=a*next[j][p-1];
        next[j][p]=v;
      }
    }
    prev=next;
  }
  // Remove every physical denominator factor to recover the numerator polynomial.
  const raw=prev[k];
  for(const a of poles) for(let j=degree;j>=1;--j) raw[j]-=a*raw[j-1];
  const rowFactor=L**BigInt(k);
  if(raw.some(x=>x%rowFactor!==0n)) throw Error("nonintegral reconstructed coefficient");
  const C=raw.map(x=>x/rowFactor);
  if(C[0]!==1n || C[d]===0n || C[d+1]!==0n || C[d+2]!==0n) throw Error("degree or normalization");
  // The archived disk contains exactly one simple positive root. Positive sign
  // at this smaller radius, together with normalization, puts it farther away.
  const q=2*k*k, rq=BigInt(q), rp=rq+1n;
  if(!(k*(k-2)<q)) throw Error("radius does not lie inside the prior single-root disk");
  let cutoff,pmax,rootUpper,separationH;
  if (strictIncrease) {
    // Exactly bisect the single positive numerator root inside the archived disk.
    function signAt(top,bottom) {
      let value=C[d], common=1n;
      for(let i=d-1;i>=0;--i) {common*=B*bottom; value=top*value+C[i]*common;}
      return value<0n?-1:value>0n?1:0;
    }
    const gap=BigInt(k*(k-2)), denom=256n*rq*gap;
    let lo=(rq+1n)*(denom/rq), hi=(gap+1n)*(denom/gap);
    const outside=hi;
    if(signAt(lo,denom)<=0 || signAt(hi,denom)>=0) throw Error("failed sign bracket");
    for(let step=0;step<8;++step) {
      const mid=(lo+hi)/2n, sign=signAt(mid,denom);
      if(sign===0) {lo=mid;hi=mid;break;}
      if(sign>0) lo=mid; else hi=mid;
    }
    if(hi>=outside) throw Error("root not separated from other poles and zeros");
    const separation=outside-hi;
    const h=(hi+separation-1n)/separation;
    let exponent=0;
    while ((1n<<BigInt(exponent))<=3n*BigInt(d)*rp) ++exponent;
    cutoff=Number(h)*exponent; pmax=cutoff;
    rootUpper=hi.toString()+"/"+denom.toString(); separationH=h.toString();
  } else {
    let signed=C[d], common=1n;
    for(let i=d-1;i>=0;--i) {common*=B*rq; signed=rp*signed+C[i]*common;}
    if(signed<=0n) throw Error("inner circle crossed the unique positive simple zero");
    let exponent=0;
    while (2**exponent<=2*d) ++exponent;
    cutoff=q*exponent; pmax=cutoff-1;
  }
  const total=poles.length;
  // Fixed-point rounding errors are residuals in the Newton recurrence. The
  // analytic 1/P coefficient bound controls them jointly after all prior steps.
  const accuracy=strictIncrease ? 1n<<144n : 64n;
  let need=accuracy*BigInt(cutoff)*BigInt((d+1)**2)*(rp**BigInt(d));
  const denNeed=2n*accuracy*BigInt(cutoff*total);
  if(denNeed>need) need=denNeed;
  const bits=need.toString(2).length, U=1n<<BigInt(bits);
  let bpow=1n; const coeff=[];
  for(let i=0;i<=d;++i) {coeff.push(U*C[i]/bpow); bpow*=B;}
  const unit=poles.filter(a=>a===B).length;
  if(unit!==2*k-1 || poles.some(a=>a!==B && (a<=0n || a*rp>B*rq))) {
    throw Error("analytic tail pole bounds failed");
  }
  const poleFixed=poles.map(a=>U*a/B), powers=poles.map(()=>U);
  let previous=0n,minIncrement=1000n*U,minOrder=0;
  const s=[0n]; let minL=1000n*U,minH=1000n*U,closestL=0,closestH=0;
  for(let p=1;p<=pmax;++p) {
    let sum=0n;
    for(let i=1,top=Math.min(d,p-1);i<=top;++i) sum+=coeff[i]*s[p-i];
    const v=-(p<=d?BigInt(p)*coeff[p]:0n)-sum/U;
    if(v>BigInt(d+1)*U || v< -BigInt(d+1)*U) throw Error("numerator approximation exceeded a priori envelope");
    s.push(v);
    let moment=-v;
    for(let i=0;i<total;++i) {powers[i]=powers[i]*poleFixed[i]/U; moment+=powers[i];}
    if(strictIncrease && p>1) {
      const diff=moment-previous;
      if(diff<minIncrement) {minIncrement=diff; minOrder=p-1;}
      if((diff<<140n)<=U) throw Error("insufficient strict increment at "+p);
    }
    previous=moment;
    let low=moment-BigInt(k)*U,high=BigInt(2*k)*U-moment;
    if(low<minL) {minL=low;closestL=p;}
    if(high<minH) {minH=high;closestH=p;}
    if(low*16n<=U || high*16n<=U) throw Error("insufficient margin at "+p);
  }
  // Decimal diagnostics are rounded down. All acceptance checks above are integers.
  const reported=x=>Number(1000000n*x/U)/1e6;
  return {side:k,degree:d,radius:(q+1)+"/"+q,tail_from:cutoff,finite_orders:pmax,
    bits,lower_margin_order:closestL,upper_margin_order:closestH,
    lower_margin_floor_six_decimals:reported(minL),upper_margin_floor_six_decimals:reported(minH),
    ...(strictIncrease ? {root_upper:rootUpper,separation_h:separationH,min_increment_order:minOrder,
      min_increment_times_2pow128_floor:((minIncrement<<128n)/U).toString(),
      absolute_error_bound:"2^-143",consecutive_difference_error_bound:"2^-142"} : {absolute_error_bound:"1/32"}),verified:true};
}

if (typeof module !== "undefined" && require.main === module) {
  const args=process.argv.slice(2);
  const strict=args[0]==="--strict-increase";
  const requested=(strict ? args.slice(1) : args).map(Number);
  if (!requested.length) throw Error("Pass one or more integer ranks in 3–20");
  for (const k of requested) console.log(JSON.stringify(certify(k,strict)));
}
