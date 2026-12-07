// Run: node decimal_distribution.mjs [upper bound]
export function distributionTable(limit=1000000) {
  if(!Number.isInteger(limit)||limit<100||limit>10000000) throw Error("choose an integer from 100 through 10000000");
  const least=new Uint32Array(limit+1);
  for(let p=2;p<=limit;p++) if(!least[p]){
    least[p]=p;
    if(p*p<=limit) for(let k=p*p;k<=limit;k+=p) if(!least[k]) least[k]=p;
  }
  const rows=[],pow=[[1n,10n],[1n,1n],[10n,1n],[100n,1n]],below=[0,0,0,0];let fixed=0;
  let avg=0,avgSquare=0,absCorrection=0,maxError=0,primeMean=0,primeVarianceScale=0;
  for(let n=2;n<=limit;n++){
    let x=n,word="",add=0,rest=0;
    while(x>1){
      const p=least[x];let e=0;
      do{x/=p;e++;}while(x>1&&least[x]===p);
      word+=String(p)+String(e);
      add+=String(p).length+1-Math.log10(p);
      rest+=String(e).length-1-(e-1)*Math.log10(p);
    }
    const c=BigInt(word),nn=BigInt(n),z=Math.log10(Number(c))-Math.log10(n);
    if(n===24&&c!==2331n)throw Error("original encoding");
    if(c===nn)fixed++;
    for(let j=0;j<pow.length;j++) if(c*pow[j][1]<=nn*pow[j][0]) below[j]++;
    const lead=Math.log10(Number(c))-word.length;
    if(lead< -1-1e-14||lead>1e-14)throw Error("leading digit");
    const discrepancy=Math.abs(z-add-rest-lead);maxError=Math.max(maxError,discrepancy);
    if(discrepancy>1e-11)throw Error("decomposition");
    avg+=z;avgSquare+=z*z;absCorrection+=Math.abs(rest+lead);
    if(least[n]===n){const h=String(n).length+1-Math.log10(n);
      primeMean+=h/n;primeVarianceScale+=h*h/n;}
    if(n===limit||/^10+$/.test(String(n))&&n>=100){
      const ct=n-1;rows.push({x:n,compared:ct,fixed,code_le_one_tenth_n:below[0],
        code_le_n:below[1],code_le_ten_n:below[2],code_le_hundred_n:below[3],
        mean_log10_ratio:avg/ct,empirical_variance:avgSquare/ct-(avg/ct)**2,
        additive_prime_mean:primeMean,additive_prime_variance_scale:primeVarianceScale,
        mean_absolute_correction:absCorrection/ct,max_identity_roundoff:maxError});
    }
  }
  return rows;
}
if(import.meta.url===new URL(process.argv[1],"file:").href)
  console.log(JSON.stringify(distributionTable(Number(process.argv[2]||1000000)),null,2));
