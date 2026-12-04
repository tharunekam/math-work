function check(){
  const primes = y => Array.from({length:y-1},(_,i)=>i+2).filter(n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true});
  const v=(n,p)=>{let e=0;while(n%p===0){n/=p;e++}return e};
  const assert=(b)=>{if(!b)throw Error("check failed")};
  let a=0,b=0,c=0;
  for(const p of primes(101).filter(p=>p!==2))for(let e=0;e<=100;e++){
    assert(BigInt(e+1)**2n<=BigInt(p===3?2:1)*BigInt(p)**BigInt(e));a++;
  }
  for(const p of primes(19))for(let d=1;d<=4;d++)for(let t=1;t<=4;t++){
    const q=p**d,n=q*t+(p===2?q-8:0);
    for(let j=1;j<Math.min(n,101);j++){
      const base=p===2?j+8:j;if(base%q){assert(v(n-j,p)===v(base,p));b++}
    }
  }
  for(let B=1;B<=500;B++){
    const E=BigInt(B+1);
    for(const j of [8n*E*E,8n*E*E+1n,16n*E*E,64n*E*E]){
      // independent integer sqrt by binary search
      let lo=0n,hi=2n*j+1n;
      while(hi-lo>1n){const mid=(hi+lo)/2n;if(mid*mid<=2n*j)lo=mid;else hi=mid}
      assert(2n*E*lo<=j);c++;
    }
  }
  return {prime_power_checks:a,valuation_transfer_checks:b,large_shift_checks:c,pass:true}
}
console.log(JSON.stringify(check()));
