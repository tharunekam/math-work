function testPrimeSupport() {
  const coeffs = [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 33, 65];
  const primes = [3, 7, 11, 19, 23, 31, 43];
  let configs = 0, pairs = 0, eligibleTests = 0, incidenceSum = 0, boosted = 0, maxBits = 0;
  function eligible(c, p) {
    for (let r=1; r<p; r++) if ((r*r-c)%p === 0) return true;
    return false;
  }
  for (const c of coeffs) for (let t=1;t<=24;t++) {
    const sites = [];
    const side = 12 + t%8;
    for(let i=0;i<side;i++) for(let j=0;j<side;j++) {
      if ((i*59+j*41+13*i*j+t*37)%11 < 5+t%6)
        sites.push([i+(t%3)*j,j-(t%2)*i]);
    }
    const n=sites.length;
    if (new Set(sites.map(v=>v.join(','))).size !== n) throw Error('noninjective sites');
    const freq = new Map();
    for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
      const x=sites[i][0]-sites[j][0],y=sites[i][1]-sites[j][1],d=x*x+c*y*y;
      freq.set(d,(freq.get(d)||0)+1); pairs++;
    }
    const rare = [...freq].filter(([,m])=>m<=n).map(([d])=>d);
    const P=primes.filter(p=>p*p<n && eligible(c,p));
    for(const scale of [1n,(1n<<BigInt(300+t))*(7n**BigInt(90+t))]) {
      const squaredScale = scale*scale;
      const norms=rare.map(d=>BigInt(d)*squaredScale);
      const supports=norms.map(d=>P.filter(p=>d%BigInt(p*p)===0n).length);
      const mass=supports.reduce((a,b)=>a+b,0);
      for(const p of P) if(!norms.some(d=>d%BigInt(p*p)===0n)) throw Error('missing prime collision');
      if(P.length>mass || mass>rare.length*Math.max(0,...supports)) throw Error('support budget');
      if(scale!==1n)boosted++;
      configs++;eligibleTests+=P.length;incidenceSum+=mass;
      maxBits=Math.max(maxBits,...norms.map(d=>d.toString(2).length));
    }
  }
  return {configurations:configs,unordered_base_pairs:pairs,prime_witnesses:eligibleTests,prime_distance_incidences:incidenceSum,large_similarity_scales:boosted,max_normalized_rare_bits:maxBits};
}
function testDoubleLog() {
  function ilog(base,n) {
    if(n<base)return 0;
    let lo=0,hi=1;
    while(BigInt(base)**BigInt(hi)<=n)hi*=2;
    while(hi-lo>1){const m=Math.floor((hi+lo)/2);if(BigInt(base)**BigInt(m)<=n)lo=m;else hi=m;}
    return lo;
  }
  let cases=0,thresholds=0,maxBits=0;
  for(const c of [1,2,3,5,15,21,65,126]) for(let k=0;k<=9;k++){
    const t=BigInt(4*c)**(3n**BigInt(k));
    for(const n of [t-1n,t,t+1n,t+2n]){
      const K=ilog(3,BigInt(ilog(4*c,n-1n)));
      if(n>t && K<k)throw Error('lower threshold');
      if(k>0 && n<=t && K>=k)throw Error('threshold side');
      const e=(3n**BigInt(K)-1n)/2n;
      if((BigInt(4*c)**(2n*e))>=n)throw Error('unusable prime product');
      if(2n*e+1n!==3n**BigInt(K))throw Error('exponent');
      maxBits=Math.max(maxBits,n.toString(2).length);cases++;
    }
    thresholds++;
  }
  return {integer_boundary_cases:cases,distinct_thresholds:thresholds,maximum_n_bits:maxBits};
}
const report = {prime_support:testPrimeSupport(),double_log:testDoubleLog()};
console.log(JSON.stringify(report,null,2));
