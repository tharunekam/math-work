function powMod(a,e,n) {
  let r=1n;
  while(e){
    if(e&1n) r=r*a%n;
    e>>=1n;
    if(e) a=a*a%n;
  }
  return r;
}
function gcd(a,b){
  while(b!==0n){const c=a%b;a=b;b=c;}
  return a<0n?-a:a;
}
function runSmooth(primes, lower, upper, amin, amax) {
  const out={total:0, oddMultiple3:0, congruence:0, prime:0, composite:[],unresolved:[]};
  function visit(k,idx,factors){
    if(idx<primes.length){
      const p=primes[idx];
      for(let j=0,kp=k;kp<=upper;kp*=p,j++){
        if(idx===0&&(j<amin||j>amax))continue;
        visit(kp,idx+1,j?[...factors,p]:factors);
      }
      return;
    }
    if(k<=lower)return;
    out.total++;
    if(k%6n===3n){out.oddMultiple3++;return;}
    const e=k**4n,n=e+1n;
    if(powMod(3n,e,n)!==1n)return;
    out.congruence++;
    if(n%2n===0n){out.composite.push([k.toString(),'2']);return;}
    let need=factors;
    for(let a=2n;a<=80n && need.length;a++){
      if(powMod(a,e,n)!==1n){out.composite.push([k.toString(),'Fermat witness '+a]);return;}
      let rem=[];
      for(const p of need){
        const g=gcd(powMod(a,e/p,n)-1n,n);
        if(g===1n)continue;
        if(g!==n){out.composite.push([k.toString(),g.toString()]);return;}
        rem.push(p);
      }
      need=rem;
    }
    if(need.length)out.unresolved.push([k.toString(),need.map(String)]);else out.prime++;
  }
  visit(1n,0,[]);
  return out;
}

function modPow(base, exponent, modulus) {
  let acc=1n;
  while(exponent>0n){
    if(exponent%2n===1n)acc=(acc*base)%modulus;
    exponent/=2n;
    base=(base*base)%modulus;
  }
  return acc;
}
function testOddPowers(first,last,maxBits){
  let total=0, localPass=0, complete=0;
  const hits=[];
  for(let seed=first;seed<=last;seed++){
    const a=BigInt(seed);
    const forced=a**4n+1n;
    for(let j=3,k=a**3n; k.toString(2).length<=maxBits; j+=2,k*=a*a){
      if(k<=200000000000n)continue;
      total++;
      if((seed%6===3)||modPow(3n,k**4n,forced)!==1n)continue;
      localPass++;
      let proper=true;
      for(let d=3;d*d<=j;d+=2){
        if(j%d!==0)continue;
        if(modPow(3n,k**4n,a**BigInt(4*d)+1n)!==1n ||
           modPow(3n,k**4n,a**BigInt(4*(j/d))+1n)!==1n){proper=false;break;}
      }
      if(!proper)continue;
      complete++;
      if(modPow(3n,k**4n,k**4n+1n)===1n)hits.push([seed,j,k.toString()]);
    }
  }
  return {first,last,maxBits,total,localPass,complete,hits};
}
if (require.main === module) {
  for (const bounds of [[0,0],[1,2],[3,7],[8,100]])
    console.log(JSON.stringify(runSmooth([2n,3n,5n,7n,11n],200000000000n,10n**16n,...bounds)));
  for (const box of [[2,5000,160],[2,32,400],[33,330,260]])
    console.log(JSON.stringify(testOddPowers(...box)));
}
