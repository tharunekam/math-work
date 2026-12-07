export function disjointStripCoordinates(labels,dimensions) {
  const dims=Array.isArray(dimensions)?dimensions:[dimensions,dimensions];
  const result=dims.map((L,a)=>labels.map((k,i)=>{
    // Bit p in totals[t] represents two disjoint sets of total length t,
    // with the first set occupying p of those units.
    const totals=Array(L+1).fill(0n);totals[0]=1n;
    for(let j=0;j<labels.length;j++)if(i!==j){
      const short=labels[j],long=short+1;
      for(let t=L;t>=short;t--){
        const u=totals[t-short],v=t>=long?totals[t-long]:0n;
        totals[t]|=u|(u<<BigInt(short))|v|(v<<BigInt(long));
      }
    }
    return [0,1].map(r=>{
      const span=k+(a===0?r:1-r);
      return (span>L?0n:totals[L-span]).toString(16);
    });
  }));
  return result;
}

export function checkStripCoordinates(labels,dimensions,domains) {
  const dims=Array.isArray(dimensions)?dimensions:[dimensions,dimensions];
  let allowed=0,impossible=0;
  for(const[a,L]of dims.entries())for(let i=0;i<labels.length;i++){
    // Group states by the length below the specified tile; bits represent
    // possible lengths above it. Each transition examines the old table.
    let upper=Array(L+1).fill(0n);upper[0]=1n;
    const cap=(1n<<BigInt(L+1))-1n;
    for(let j=labels.length-1;j>=0;j--)if(i!==j){
      const k=labels[j],t=k+1,old=upper;
      upper=old.map((value,p)=>(value|(value<<BigInt(k))|(value<<BigInt(t))|
                               (p>=k?old[p-k]:0n)|(p>=t?old[p-t]:0n))&cap);
    }
    for(let r=0;r<2;r++){
      const span=labels[i]+(a===0?r:1-r),submitted=BigInt("0x"+domains[a][i][r]);let built=0n;
      for(let p=0;p+span<=L;p++){
        if(upper[p]&(1n<<BigInt(L-span-p))){built|=1n<<BigInt(p);allowed++;}else impossible++;
      }
      if(built!==submitted)throw Error("Unmatched two-sided strip origin");
    }
  }
  return{allowed,impossible,dimensions:dims,tiles:labels.length};
}

export function bruteStripCoordinates(labels,dims){
  return dims.map((L,a)=>labels.map((k,i)=>{
    const found=[0n,0n];
    function build(j,below,above){
      if(below+above+k>L)return;
      if(j===labels.length){
        for(let r=0;r<2;r++)if(below+above+k+(a===0?r:1-r)===L)found[r]|=1n<<BigInt(below);
        return;
      }
      build(j+1,below,above);
      if(j===i)return;
      for(const u of[labels[j],labels[j]+1]){
        build(j+1,below+u,above);build(j+1,below,above+u);
      }
    }
    build(0,0,0);return found.map(x=>x.toString(16));
  }));
}
