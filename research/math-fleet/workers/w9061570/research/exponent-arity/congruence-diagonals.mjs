function congruenceDiagonal(k,maxPrime=1500,windowQuota=48) {
  const exponent=k-2;
  if(k<5 || k>19 || maxPrime<100 || windowQuota<1)throw Error("unsupported bounds");
  const value=n=>10n**BigInt(String(n).length), K=BigInt(k), E=BigInt(exponent);
  const maxGain=15n*10n**(2n*K-2n);
  if(10n*BigInt(maxPrime)**(E-1n)<maxGain*value(exponent))throw Error("prime horizon not proved");
  if(2n**159n<=160n*maxGain)throw Error("exponent horizon not proved");
  const composite=new Uint8Array(maxPrime+1), primes=[];
  for(let i=2;i<=maxPrime;i++)if(!composite[i]){
    primes.push(i);
    for(let j=i*i;j<=maxPrime;j+=i)composite[j]=1;
  }
  const primeSet=new Set(primes),widths=new Map(),digits=new Map(), costs=new Map();
  for(const p of primes){
    widths.set(p,value(p));
    digits.set(p,String(p).length);
  }
  const allowed=p=>(p!==2||exponent%2===0)&&(p!==5||exponent%5===0);
  function powers(p){
    if(costs.has(p))return costs.get(p);
    const arr=[];
    let pow=1n;
    for(let a=1;a<160;a++){
      const dp=value(a),w=1000n*pow/dp;
      if(w*dp!==1000n*pow)throw Error("nonintegral exponent cost");
      pow*=BigInt(p);
      arr.push([a,w,pow,widths.get(p)*dp,BigInt(p)*dp+BigInt(a)]);
    }
    arr.sort((a,b)=>a[1]===b[1]?a[0]-b[0]:a[1]<b[1]?-1:1);
    costs.set(p,arr);
    return arr;
  }
  function inverse(a,m){
    if(m===1n)return 0n;
    let s=1n,t=0n,x=a,y=m;
    while(y){
      const q=x/y;
      [x,y]=[y,x%y];
      [s,t]=[t,s-q*t];
    }
    if(x!==1n)throw Error("residue class not invertible");
    return (s%m+m)%m;
  }
  function gcd(a,b){
    while(b)[a,b]=[b,a%b];
    return a;
  }
  function parse(s,position,r,previous,Q,factor){
    if(!r)return position===s.length&&factor===1n;
    if(s[position]==="0"||position+2*r>s.length)return false;
    let p=0;
    for(let j=position;j+1<s.length;j++){
      p=p*10+Number(s[j]);
      if(p>=Q)break;
      if(p<=previous||!primeSet.has(p)||!allowed(p))continue;
      const z=BigInt(p);
      if(factor%z)continue;
      let co=factor,a=0;
      do{
        co/=z;
        a++;
      }
      while(co%z===0n);
      const word=String(a);
      if(s.startsWith(word,j+1)&&parse(s,j+1+word.length,r-1,p,Q,co))return true;
    }
    return false;
  }
  const result={
    k,exponent,maxPrime,windowQuota,states:0,windows:0,lengths:0,candidates:0,maxQ:0,fixed:[]
  };
  for(const q of primes.slice(k-1)){
    const Q=BigInt(q), Qe=Q**E, B=value(q)*value(exponent), end=Q*value(exponent)+E;
    if(10n*Q**(E-1n)>=maxGain*value(exponent))continue;
    const ordinary=primes.filter(p=>p<q&&allowed(p));
    if(ordinary.length<k-1)continue;
    const dp=Array.from({
      length:ordinary.length+1
    },()=>new Array(k));
    dp[ordinary.length][0]=[1n,1n];
    for(let i=ordinary.length-1;i>=0;i--){
      dp[i][0]=[1n,1n];
      const z=ordinary[i],n=10n*widths.get(z),d=BigInt(z);
      for(let r=1;r<=Math.min(k-1,ordinary.length-i);r++){
        const a=dp[i+1][r],b=dp[i+1][r-1],v=[n*b[0],d*b[1]];
        dp[i][r]= !a||v[0]*a[1]>=v[1]*a[0]?v:a;
      }
    }
    function seek(i,r,F,C,last){
      if(i+r>ordinary.length)return;
      const limit=F*Qe,gn=(C+1n)*B*dp[i][r][0],gd=limit*dp[i][r][1];
      if(gn<=gd)return;
      const div=gcd(B,limit);
      if(end%div)return;
      result.states++;
      result.maxQ=Math.max(result.maxQ,q);
      if(!r){
        if(limit===C*B+end)result.fixed.push(String(limit));
        return;
      }
      const z=BigInt(ordinary[i]);
      let low=0,high=0;
      for(let j=0;j<r;j++){
        low+=digits.get(ordinary[i+j])+1;
        high+=digits.get(ordinary.at(-1-j))+1;
      }
      if(10n*gn>gd*z**9n)high+=r;
      if(100n*gn>gd*z**99n)high+=r;
      const mod=limit/div;
      if(C&&10n**BigInt(high)<=BigInt(windowQuota)*mod){
        result.windows++;
        const target=(-(end/div)*inverse(B/div,mod)%mod+mod)%mod;
        for(let w=low;w<=high;w++){
          result.lengths++;
          const dw=10n**BigInt(w),base=C*dw;
          let y=(target-base%mod+mod)%mod;
          if(y<dw/10n)y+=((dw/10n-y+mod-1n)/mod)*mod;
          for(;y<dw;y+=mod){
            result.candidates++;
            const N=(base+y)*B+end;
            if(N%limit)throw Error("inconsistent reconstructed multiple");
            if(parse(String(y),0,r,last,q,N/limit))result.fixed.push(String(N));
          }
        }
        return;
      }
      for(let j=i;j+r<=ordinary.length;j++){
        const p=ordinary[j];
        for(const [a,w,pow,m,b]of powers(p)){
          if(w*gd>=100n*gn)break;
          seek(j+1,r-1,F*pow,C*m+b,p);
        }
      }
    }
    seek(0,k-1,1n,0n,1);
  }
  return result;
}
function cofactorDiagonalWindow(k,qLow,qHigh) {
  const e=k-2;
  if(k<5||k>19)throw Error("unsupported terminal");
  const D=n=>10n**BigInt(String(n).length),pow10=Array.from({
    length:180
  },(_,i)=>10n**BigInt(i));
  const primes=[], powers=new Map();
  if(10n*BigInt(qHigh)**BigInt(e-1)<15n*10n**BigInt(2*k-2)*D(e))throw Error('prime horizon');
  if(2n**159n<=160n*15n*10n**BigInt(2*k-2))throw Error('exponent horizon');
  for(let n=2;n<=qHigh;n++)if(primes.every(p=>n%p)){
    primes.push(n);
    if(n===2&&e%2||n===5&&e%5)continue;
    let z=1n;
    const rows=[];
    for(let a=1;a<160;a++){
      const eta=1000n*z/D(a);
      if(eta*D(a)!==1000n*z)throw Error("inexact");
      z*=BigInt(n);
      rows.push({
        a,eta,pow:z,width:D(n)*D(a),block:BigInt(n)*D(a)+BigInt(a)
      });
    }
    rows.sort((x,y)=>x.eta<y.eta?-1:x.eta>y.eta?1:0);
    powers.set(n,rows);
  }
  const byGain=(a,b)=>Number(D(b)*BigInt(a)-D(a)*BigInt(b))||a-b;
  function invert(a,m){
    let x=0n,y=1n,b=m;
    while(a){
      const t=b/a;
      [b,a]=[a,b-t*a];
      [x,y]=[y,x-t*y];
    }
    if(b!==1n)throw Error("non-unit modulus");
    return (x%m+m)%m;
  }
  const out={
    k,e,qLow,qHigh,states:0,windows:0,congruences:0,fullFactorMatches:0,largestReachedQ:0,fixed:[]
  };
  for(const q of primes.slice(k-1)){
    if(q<qLow||q>qHigh)continue;
    const Q=BigInt(q),endPower=Q**BigInt(e),endBlock=Q*D(e)+BigInt(e),endWidth=D(q)*D(e);
    if(10n*Q**BigInt(e-1)>=15n*10n**BigInt(2*k-2)*D(e))continue;
    const p=primes.filter(x=>x<q&&(x!==2||e%2===0)&&(x!==5||e%5===0));
    if(p.length<k-1)continue;
    const cache=new Array(p.length+1);
    cache[p.length]=[[1n,1n]];
    let best=[];
    const overall=p.slice().sort(byGain).slice(0,k-1);
    if(overall.reduce((v,d)=>v*10n*D(d),endWidth)<=overall.reduce((v,d)=>v*BigInt(d),endPower))continue;
    for(let j=p.length-1;j>=0;j--){
      best.push(p[j]);
      best.sort(byGain);
      if(best.length>=k)best.pop();
      const sums=[[1n,1n]];
      for(const prime of best){
        const a=sums.at(-1);
        sums.push([a[0]*10n*D(prime),a[1]*BigInt(prime)]);
      }
      cache[j]=sums;
    }
    function visit(i,r,P,C){
      if(p.length-i<r)return;
      const top=cache[i][r],m=P*endPower,num=(C+1n)*endWidth*top[0],den=m*top[1];
      if(num<=den)return;
      out.states++;
      out.largestReachedQ=Math.max(out.largestReachedQ,q);
      if(!r){
        const n=P*endPower,code=C*endWidth+endBlock;
        if(n===code)out.fixed.push(String(n));
        return;
      }
      const minP=BigInt(p[i]);
      let loW=0,hiW=0;
      for(let j=0;j<r;j++){
        loW+=String(p[i+j]).length+1;
        hiW+=String(p[p.length-1-j]).length+1;
      }
      // If any intermediate exponent has at least 2 (respectively 3)
      // digits, it costs at least p_min^9/10 (respectively p_min^99/100).
      // For 100..159 the latter is also at least the former.
      if(10n*num>den*minP**9n)hiW+=r;
      if(100n*num>den*minP**99n)hiW+=r;
      let aa=m,bb=endWidth;
      while(bb>0n){
        [aa,bb]=[bb,aa%bb];
      }
      const g=aa;
      if(endBlock%g)return;
      const period=endWidth/g;
      if(C && g*pow10[hiW]<=64n*m){
        out.windows++;
        const res=period===1n?0n:((endBlock/g)*invert(m/g%period,period))%period;
        for(let w=loW;w<=hiW;w++){
          const scale=pow10[w]*endWidth,min=(C*scale+endBlock+m-1n)/m,max=((C+1n)*scale-1n)/m;
          let t=min+(res-min%period+period)%period;
          while(t<=max){
            out.congruences++;
            let co=t,word="",count=0;
            for(let j=i;j<p.length&&co>1n;j++){
              const z=BigInt(p[j]);
              if(co%z!==0n)continue;
              let a=0;
              do{
                co/=z;
                a++;
              }
              while(co%z===0n);
              word+=String(p[j])+String(a);
              if(++count>r)break;
            }
            if(co===1n&&count===r&&word.length===w){
              out.fullFactorMatches++;
              const code=(C*pow10[w]+BigInt(word))*endWidth+endBlock;
              if(m*t===code)out.fixed.push(String(code));
            }
            t+=period;
          }
        }
        return;
      }
      for(let j=i;j+r<=p.length;j++){
        const z=p[j];
        for(const v of powers.get(z)){
          if(v.eta*den>=100n*num)break;
          visit(j+1,r-1,P*v.pow,C*v.width+v.block);
        }
      }
    }
    visit(0,k-1,1n,0n);
  }
  return out;
}
function verifyWindowArithmetic() {
  function gcd(a,b) {
    while (b !== 0n) [a,b] = [b,a%b];
    return a;
  }
  function inverse(a,m) {
    if (m === 1n) return 0n;
    let x=0n,y=1n,b=m;
    while (a !== 0n) {
      const q=b/a;
      [b,a]=[a,b%a];
      [x,y]=[y,x-q*y];
    }
    if (b!==1n) throw Error("inverse of a nonunit");
    return (x%m+m)%m;
  }
  let cases=0, positive=0, nonunit=0, impossible=0;
  for(const C of [1n,2n,19n,21n]) for(const s of [10n,100n])
  for(const B of [10n,100n,1000n]) for(const b of [2n,7n,12n,31n,73n,104n]) {
    if(b>=B)continue;
    for(let m=1n;m<=50n;m++) {
      cases++;
      const g=gcd(B,m), original=[],cofactors=[],digits=[];
      for(let y=s/10n;y<s;y++){
        const N=(C*s+y)*B+b;
        if(N%m===0n)original.push(String(N));
      }
      if(b%g===0n) {
        const modulus=m/g, step=B/g;
        const r=(-(b/g)*inverse(B/g,modulus)%modulus+modulus)%modulus;
        let y=(r-C*s%modulus+modulus)%modulus;
        if(y<s/10n)y+=((s/10n-y+modulus-1n)/modulus)*modulus;
        for(;y<s;y+=modulus)digits.push(String((C*s+y)*B+b));
        const target=(b/g*inverse(m/g,step))%step;
        const lo=((C*s+s/10n)*B+b+m-1n)/m, hi=((C+1n)*s*B-1n)/m;
        for(let t=lo+(target-lo%step+step)%step;t<=hi;t+=step)cofactors.push(String(m*t));
      }
      else impossible++;
      if(original.length){
        positive++;
        if(g>1n)nonunit++;
      }
      if(JSON.stringify(original)!==JSON.stringify(cofactors)||JSON.stringify(original)!==JSON.stringify(digits))throw Error("residue reconstruction disagrees with direct enumeration");
    }
  }
  return {
    cases,positive,nonunit,impossible
  };
}
import {
  readFileSync
}
from 'node:fs';
import assert from 'node:assert/strict';
const receipt = JSON.parse(readFileSync(new URL('./congruence-diagonals.json', import.meta.url)));
assert.deepEqual(verifyWindowArithmetic(), receipt.controls);
const requested = process.argv.slice(2).map(Number);
const rows = receipt.rows.filter(row => !requested.length || requested.includes(row.k));
assert(rows.length > 0 && requested.every(k => rows.some(row => row.k === k)));
for (const row of rows) {
  const a = congruenceDiagonal(row.k, row.primeCap, 32);
  const b = cofactorDiagonalWindow(row.k, 2, row.primeCap);
  assert.deepEqual([a.states,a.candidates,a.fixed], [row.decimalStates,row.decimalCandidates,row.fixed]);
  assert.deepEqual([b.states,b.congruences,b.fixed], [row.cofactorStates,row.cofactorCandidates,row.fixed]);
  console.log(JSON.stringify({
    decimal:a,cofactor:b
  }));
}
