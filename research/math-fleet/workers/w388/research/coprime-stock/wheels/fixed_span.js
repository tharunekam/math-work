function gcd(a,b){return b===0 ? a : gcd(b,a%b);}
function histogram(P,s){
  const out={};
  for(let a=0;a<P;a++){
    if(gcd(a,P)!==1||gcd(a+s,P)!==1)continue;
    let rank=0;
    for(let j=1;j<=s;j++)if(gcd(a+j,P)===1)rank++;
    out[rank]=(out[rank]||0)+1;
  }
  return out;
}
function binom(n,k){
  let a=1n;
  for(let i=0;i<k;i++)a=a*BigInt(n-i)/BigInt(i+1);
  return a;
}
function transfer(old,s,primes){
  const out={};
  for(const [oldRank,count] of Object.entries(old)){
    const m=Number(oldRank);
    for(let r=Math.max(1,m-primes.length);r<=m;r++){
      const dropped=m-r;
      let multiple=0n;
      for(let i=0;i<=dropped;i++){
        let term=binom(dropped,i);
        for(const q of primes)term*=BigInt(q-r+1-(s%q===0?1:2)-i);
        multiple+=i%2?-term:term;
      }
      multiple*=binom(m-1,dropped)*BigInt(count);
      if(multiple<0n)throw Error('negative transfer weight');
      if(multiple)out[r]=(out[r]||0n)+multiple;
    }
  }
  return Object.fromEntries(Object.entries(out).map(([k,v])=>[k,Number(v)]));
}
function verify(){
  const report=[];
  for(const [P,primes] of [[1,[2,3]],[6,[5,7,11]],[15,[2,7]],[30,[7,11]],[210,[11,13]]]){
    let minimum=P+1,last=null;
    for(let i=0;i<=2*P;i++)if(gcd(i,P)===1){
      if(last!==null)minimum=Math.min(minimum,i-last);last=i;
    }
    const bound=minimum*Math.min(...primes);
    const child=P*primes.reduce((a,b)=>a*b,1),ends=[];
    for(let s=1;s<=bound;s++){
      const old=histogram(P,s),actual=histogram(child,s),claimed=transfer(old,s,primes);
      if(JSON.stringify(actual)!==JSON.stringify(claimed))throw Error('full distribution mismatch');
      if(s===bound)ends.push({s,old,child:actual});
    }
    report.push({P,primes,child,minimum,checked_spans:bound,equality:ends[0]});
  }
  return report;
}

process.stdout.write(JSON.stringify(verify(),null,2)+"\n");
