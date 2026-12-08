function polynomialBankAudit() {
  const P=20;
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function lcm(a,b){return a/gcd(a,b)*b;}
  function prime(n){if(n<2)return false;for(let q=2;q*q<=n;q++)if(n%q===0)return false;return true;}
  const xs=[],ds=[];
  for(let b=0;b<=4;b++)for(let c=0;c<=8;c++)for(let d=0;d<=1;d++)xs.push([b,c,d]);
  for(let a=0;a<=3;a++)for(let b=0;b<=3;b++)for(let c=0;c<=3;c++)ds.push([a,b,c]);
  function evalAt(g,k){return BigInt(g[0])+BigInt(k)*(BigInt(g[1])+BigInt(k)*BigInt(g[2]));}
  function match(k,record) {
    const n=BigInt(1+P*k),values=ds.map(d=>evalAt(d,k));
    let hits=0;
    for(let i=0;i<xs.length;i++){
      const x=evalAt(xs[i],k);
      if(n>=5n*x || 5n*x>3n*n)continue;
      const f=5n*x-n,possible=[];
      for(let j=0;j<ds.length;j++)if(values[j]>0n && x%values[j]===0n)possible.push(j);
      for(const a of possible)for(const b of possible){
        if((values[a]+values[b])%f===0n || (values[a]+n*values[b])%f===0n){
          hits++;
          if(record) record.add((i*ds.length+a)*ds.length+b);
        }
      }
    }
    return hits;
  }
  let period=1,threshold=3*P+3;
  for(const [B,C,D] of xs)if(B>0) {
    period=lcm(period,5*B-1);
    for(const [a] of ds)period=lcm(period,a||B+1);
  }else if(D===0&&5*C>P){
    const s=5*C-P;
    for(const a of ds)for(const b of ds){
      const f=[a[0]+b[0],a[1]+b[1],a[2]+b[2]];
      const w=[f[0],f[1]+P*b[0],f[2]+P*b[1],P*b[2]];
      for(const g of [f,w]){
        let m=0;for(const v of g)m=m*s+v;
        threshold=Math.max(threshold,m+1);
      }
    }
  }
  const successful=new Set(),small=[];
  for(let k=1;k<=1000;k++)if(prime(1+P*k)){
    const hits=match(k,successful);
    if(hits)small.push([k,1+P*k,hits]);
  }
  let k=(Math.floor(threshold/period)+1)*period;
  while(!prime(1+P*k))k+=period;
  if(match(k,null)!==0)throw Error("a bank rule escaped the obstruction");
  return {P,firstDenominatorPolynomials:xs.length,divisorPolynomials:ds.length,
    rules:xs.length*ds.length**2,commonPeriod:period,threshold,escapeIndex:k,
    escapePrime:1+P*k,successfulRulesUpToIndex1000:successful.size,
    primesHitUpToIndex1000:small.length,firstTenHits:small.slice(0,10)};
}
console.log(JSON.stringify(polynomialBankAudit(),null,2));
