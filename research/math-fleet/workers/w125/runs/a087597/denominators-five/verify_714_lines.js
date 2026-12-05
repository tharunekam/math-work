// Exact W125 classification of centered lines with 100 < v <= 225 and 5 | v.
// Run: node verify_714_lines.js
function checkLines() {
  const period=2520, result={slopes:0,orbits:0,reverseStates:0,fixedWords:0,movingFamilies:0,longestOrbit:0,qualifyingPairs:0};
  const certificates=[];
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
  function mod(a,p){return ((a%p)+p)%p}
  function integerRoot(n){if(n<2n)return n;let t=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(t+n/t)/2n;if(z>=t)return t;t=z}}
  function read(d){let x=0n;for(let i=d.length-1;i>=0;--i)x=10n*x+BigInt(d[i]);return x}
  function trace(u,v,last,brute){
    const P=u*u,Q=v*v;let a=last,K=(P-Q)/8;
    const seen=new Map(),digits=[],starts=[];let inv=1;
    while(mod((5-2*P)*inv,10)!==1)++inv;
    function key(){return (K+Q)*10+a}
    while(!seen.has(key())){
      seen.set(key(),digits.length);if(a>0&&K===-P*a)starts.push(digits.length);digits.push(a);
      if(brute){
        const candidates=[];
        for(let b=0;b<10;b++){
          const t=K+P*a-Q*Math.abs(a-b);
          if(t%10===0&&t/10>=-Q&&t/10<=P&&(t/10+P*b)%5===0)candidates.push([b,t/10]);
        }
        if(candidates.length!==1)throw Error("predecessor ambiguity");
        [a,K]=candidates[0];
      }else{
        const s=K+P*a-25*a;
        if(s%5!==0)throw Error("incompatible residue");
        const b=mod((s/5)*inv,10), t=K+P*a-Q*Math.abs(a-b);
        if(t%10||t/10 < -Q || t/10>P)throw Error("invalid inverse");
        a=b; K=t/10;
      }
    }
    return {mu:seen.get(key()),digits,starts};
  }
  const primes=[];for(let p=3;p<=10000;p+=2){if(p!==5 && !primes.some(q=>q*q<=p&&p%q===0)&&p%5!==0)primes.push(p)}
  function certify(u,v,last,mu,digits,i){
    const q=BigInt(v*v),len=digits.length-mu,A=10n**BigInt(len);
    const z=(m)=>{const y=8n*m+1n;if(y%q)throw Error("nonintegral normalization");return y/q};
    const lo=read(digits.slice(0,mu)),cyc=read(digits.slice(mu)),end=read(digits.slice(mu,i+1)),D=10n**BigInt(mu);
    const z0=z(read(digits.slice(0,i+1))),z1=z(lo+D*(cyc+A*end)),B=z1-A*z0;
    let alive=Array.from({length:period},(_,k)=>k);const chosen=[];
    for(const p of primes){
      const Pb=BigInt(p),f=Number(A%Pb),g=Number((B%Pb+Pb)%Pb),x0=Number(z0%Pb);
      const squares=new Set();for(let k=0;k<p;k++)squares.add(k*k%p);
      const allowed=[];let x=x0;
      do{allowed.push(squares.has(x));x=(f*x+g)%p;}while(x!==x0&&allowed.length<=period);
      if(x!==x0||period%allowed.length!==0)continue;
      const next=alive.filter(k=>allowed[k%allowed.length]);if(next.length===alive.length)continue;
      // Independent verification at this modulus by actual cyclic block insertion
      // in the original word, before taking the normalized residue.
      const modulus=q*Pb;
      let high=end%modulus;const F=A%modulus,J=cyc%modulus,L=lo%modulus,E=D%modulus;
      for(let k=0;k<=period;k++){
        const y=(8n*(L+E*high)+1n)%modulus;if(y%q)throw Error("bad digit normalization");
        const value=Number(y/q);
        if(k===period&&value!==x0)throw Error("failed word-period closure");
        if(squares.has(value)!==allowed[k%allowed.length])throw Error("square-mask mismatch");
        high=(J+F*high)%modulus;
      }
      alive=next;chosen.push([p,allowed.length,alive.length]);if(!alive.length)break;
    }
    if(alive.length)throw Error("unresolved exponent");
    return {u,v,last,tail:mu,periodDigits:len,firstInitial:i,primeMasks:chosen};
  }
  for(let v=101;v<=225;v+=2){
    if(v%5)continue;
    for(let u=1;u<v;u+=2){
      if(gcd(u,v)!==1)continue;
      result.slopes++;
      for(let a=0;a<10;a++){
        if(((u*u-v*v)/8+u*u*a)%5)continue;
        const first=trace(u,v,a,false),second=trace(u,v,a,true);
        if(JSON.stringify(first)!==JSON.stringify(second))throw Error("orbit mismatch");
        const {mu,digits,starts}=first;
        result.orbits++;result.reverseStates+=digits.length;result.longestOrbit=Math.max(result.longestOrbit,digits.length);
        for(const i of starts){
          if(i<mu){
            result.fixedWords++;
            const m=read(digits.slice(0,i+1)),y=8n*m+1n,n=integerRoot(y);
            if(n*n===y&&n%BigInt(v)===0n)result.qualifyingPairs++;
          }else{result.movingFamilies++;certificates.push(certify(u,v,a,mu,digits,i))}
        }
      }
    }
  }
  const expected=[714,1428,553194,32,32,2047,0];
  if(JSON.stringify(Object.values(result))!==JSON.stringify(expected))throw Error("independent W125 inventory count mismatch");
  return {summary:result,exponentPeriod:period,certificates};
}
console.log(JSON.stringify(checkLines(), null, 2));
