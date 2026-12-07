export function evenHigherTerminal() {
  const primes=[2,3,5,7,11,13,17,19,23,29,31],D=n=>10n**BigInt(String(n).length);
  const answer={terminal_cases:0,comparisons:0,visits:0,fixed:[]};
  for(const q of primes)for(let b=4;b<=26;b+=2){
    if((q===5&&b%5!==0)||(q>2&&b===4))continue;
    const endPower=BigInt(q)**BigInt(b),endWidth=D(q)*D(b),endCode=BigInt(String(q)+b);
    const need5=b%5===0,other=primes.filter(p=>p<q&&(p!==5||need5));
    const gains=Array.from({length:other.length+1},(_,i)=>{
      let n=1n,d=1n;for(const p of other.slice(i)){const a=10n*D(p),z=BigInt(p*p);if(a>z){n*=a;d*=z;}}
      return [n,d];});
    const powers=other.map(p=>Array.from({length:25},(_,i)=>{
      const e=i+2;return [BigInt(p)**BigInt(e),D(p)*D(e),BigInt(String(p)+e)];}));
    function enumerate(i,F,C,with2,with5){
      const [n,d]=gains[i];if((C+1n)*n*endWidth<=F*d*endPower)return;
      answer.visits++;
      if(with2&&with5===need5){answer.comparisons++;if(F*endPower===C*endWidth+endCode)answer.fixed.push(String(F*endPower));}
      for(let j=i;j<other.length;j++){
        const p=other[j];if(!with2&&p>2)break;
        if(need5&&!with5&&p>5)break;
        for(const [pe,w,v]of powers[j])enumerate(j+1,F*pe,C*w+v,with2||p===2,with5||p===5);
      }
    }
    answer.terminal_cases++;enumerate(0,1n,0n,q===2,q===5);
  }
  return answer;
}
