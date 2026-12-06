function auditResidues(){
  const base=[1n,0n];const res={checked_depths:0,finite_seeds:0,equivalence_checks:0,normalized_initial_runs:0,strictly_after_examples:0,largest_depth:0};
  for(let d=0;d<=256;d++){
    if(d>=2)base[d]=4n*base[d-2]+2n;
    const scale=1n<<BigInt(d),f=d%2===0?5n:1n;
    if(3n*base[d]+2n!==scale*f||base[d]>=2n*scale)throw Error("residue formula");
    res.checked_depths++;
  }
  for(let n=0;n<131072;n++){
    const v=3n*BigInt(n)+2n;let d=0;
    for(let y=v;(y&1n)===0n;y>>=1n)d++;
    for(let k=0;k<=20;k++){
      if((d===k)!==(BigInt(n)%(1n<<BigInt(k+1))===base[k]))throw Error("finite residue");
      res.equivalence_checks++;
    }
    res.largest_depth=Math.max(res.largest_depth,d);res.finite_seeds++;
  }
  for(let p=2;p<=10;p++)for(let z=1;z<(1<<p)-1;z+=2){
    let d=0;while(((z>>((d+1)%p))&1)===1)d++;
    for(let q=0;q<4;q++){
      const seed=(1n<<BigInt(d+1))*BigInt(q)+base[d];let n=seed,t=0;
      for(;t<256;t++){
        const w=(z>>>(t%p))&1,expected=(z>>>((t+1)%p))&1;
        if(w&&Number(n&1n)===expected)break;
        n=(n>>1n)^(n|(2n*n+BigInt(w)));
      }
      if(t<=d)throw Error("premature witness in normalized run");
      res.normalized_initial_runs++;
      if(t<256)res.strictly_after_examples++;
    }
  }
  return res;
}
console.log(JSON.stringify(auditResidues(),null,2));
