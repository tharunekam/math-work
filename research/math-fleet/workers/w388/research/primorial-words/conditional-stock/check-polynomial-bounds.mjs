function checkBounds() {
  const primes=[];
  for(let p=2;p<=127;p++){
    let yes=true; for(let j=2;j*j<=p;j++) if(p%j===0) yes=false;
    if(yes) primes.push(p);
  }
  function binomial(a,b){
    let v=1n; for(let i=0;i<b;i++) v=v*BigInt(a-i)/BigInt(i+1); return v;
  }
  function signs(co, n, num, den, lower){
    for(let j=0;j<=n;j++){
      let v=0n;
      for(let r=0;r<=n-j;r++){
        const t=co[r]*binomial(n-r,j)*num**BigInt(n-j-r)*den**BigInt(r);
        v += r%2 ? -t : t;
      }
      if(lower && (n-j)%2) v = -v;
      if(v<0n) return false;
    }
    return true;
  }
  let cases=0,signsChecked=0;
  const examples=[];
  for(const L of [4,6,10,15,20,32,49,64]){
    for(const x of [11,23,47,79,127]){
      if(x<L) continue;
      for(let k=0;k<=Math.min(10,Math.ceil((L+1)/2));k++){
        for(let n=1;n<=Math.min(12,Math.ceil((L+1)/2)-k);n++){
          const ds=primes.filter(p=>p>L&&p<=x).map(p=>p-k);
          const h=Math.max(1,Math.floor(L/4));
          if(ds.some(d=>d<=n+h)) continue;
          const co=Array.from({length:n+1},(_,r)=>ds.reduce((a,d)=>a*BigInt(d-r),binomial(n,r)));
          let un=BigInt(n+h),ud=BigInt(h),ln=BigInt(h),ld=BigInt(h+n);
          for(const d of ds){
            un*=BigInt(d+h-1); ud*=BigInt(d+h);
            ln*=BigInt(d-n-h); ld*=BigInt(d-n-h+1);
          }
          if(!signs(co,n,un,ud,false)||!signs(co,n,ln,ld,true))
            throw Error(JSON.stringify({L,x,k,n,h}));
          cases++;
          signsChecked+=2*(n+1);
        }
      }
    }
  }
  return {maxPrime:127,widths:[4,6,10,15,20,32,49,64],cutoffs:[11,23,47,79,127],
    parameter_products:cases,exact_rational_shifted_coefficient_signs:signsChecked};
}
console.log(JSON.stringify(checkBounds(),null,2));
