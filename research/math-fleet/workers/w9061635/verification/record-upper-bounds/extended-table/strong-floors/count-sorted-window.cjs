function diagonalWindowSize(k, m) {
  const upper=BigInt(m), product=upper*(upper+1n), seed=[];
  for(let n=2;seed.length<k;n++) if(seed.every(p=>n%p)) seed.push(n);
  const primorial=seed.reduce((a,p)=>a*BigInt(p),1n), ceiling=Number(product/(primorial/BigInt(seed.at(-1))));
  const sieve=new Uint8Array(ceiling+1);sieve.fill(1);sieve[0]=sieve[1]=0;
  for(let d=2;d*d<=ceiling;d++)if(sieve[d])for(let x=d*d;x<=ceiling;x+=d)sieve[x]=0;
  const all=[],pi=new Int32Array(ceiling+1);
  for(let i=2;i<=ceiling;i++){if(sieve[i])all.push(i);pi[i]=all.length;}
  const p=all.map(BigInt),mins=all.map((_,i)=>{let t=[1n];for(let j=i;j<Math.min(i+k,p.length);j++)t.push(t.at(-1)*p[j]);return t});
  let supports=0,multiples=0,penultimate=0,internal=0;
  const suffix = function(start,missing,cap) {
    if(missing===1){
      penultimate++;
      const max=Number(cap);
      if(max>ceiling)throw Error('invalid final cutoff');
      supports+=Math.max(0,pi[max]-start);
      for(let d=1;d*all[start]<=max;d++)multiples+=pi[Math.floor(max/d)]-start;
      return;
    }
    internal++;
    for(let i=start;i+missing<=all.length;i++){
      if(mins[i][missing]>cap)break;
      suffix(i+1,missing-1,cap/p[i]);
    }
  };
  suffix(0,k,product);
  return {k,upper:String(upper),cap:String(product),primes:all.length,largest_permitted:ceiling,ratio:String(product/primorial),supports,multiples,penultimate,internal};
}
if (require.main === module) {
  const [degree,upper] = process.argv.slice(2);
  console.log(JSON.stringify(diagonalWindowSize(Number(degree),upper),null,2));
}
module.exports = {diagonalWindowSize};
