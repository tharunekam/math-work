function spencerBounds(maxK) {
  function choose(n,k){
    if(k<0||BigInt(k)>n)return 0n;
    let z=1n;
    for(let i=0;i<k;i++)z=z*(n-BigInt(i))/BigInt(i+1);
    return z;
  }
  const rows=[];
  for(let k=3;k<=maxK;k++){
    const pairs=BigInt(k*(k-1)/2),bound=1n<<pairs;
    const ok=n=>6n*(pairs*choose(n,k-2)+1n)<=bound;
    if(!ok(BigInt(k))){rows.push({k,largest_sufficient_n:null});continue}
    let lo=BigInt(k),hi=2n*lo;
    while(ok(hi)){lo=hi;hi*=2n;}
    while(hi>lo+1n){const m=(hi+lo)/2n;if(ok(m))lo=m;else hi=m;}
    if(!ok(lo)||ok(lo+1n))throw Error("maximality check failed");
    rows.push({k,largest_sufficient_n:lo.toString(),lower_bound:(lo+1n).toString()});
  }
  return {verified_integer_condition:"6*(C(k,2)*C(n,k-2)+1) <= 2^C(k,2). Since e<3, this suffices for Spencer's local-lemma criterion.",range:[3,maxK],rows};
}

process.stdout.write(JSON.stringify(spencerBounds(128),null,2)+"\n");
