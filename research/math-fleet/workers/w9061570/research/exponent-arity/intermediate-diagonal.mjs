function checkIntermediateDiagonal(low,high) {
  const primes=[],place=n=>10n**BigInt(String(n).length);
  for(let p=2;p<=1500;p++)if(primes.every(d=>p%d!==0))primes.push(p);
  const out=[],fixed=[],cache=new Map();
  for(let k=low;k<=high;k++){
    const e=k-2;let supports=0,trials=0,maxN=0n,largestPrime=0;const hi=15n*10n**BigInt(2*k-2);
    for(let qi=k-1;qi<primes.length;qi++){
      const q=primes[qi],QB=BigInt(q);
      const etN=QB**BigInt(e-1),etD=place(e)/10n;
      if(etN>=hi*etD)continue;
      const eligible=primes.slice(0,qi).filter(p=>(p!==2||e%2===0)&&(p!==5||e%5===0));
      const pres=[];
      if(e%2===0&&q!==2)pres.push(2);if(e%5===0&&q!==5)pres.push(5);
      if(eligible.length<k-1)continue;
      const t=10n**BigInt(k),rank=(a,b)=>Number(place(b)*BigInt(a)-place(a)*BigInt(b));
      for(let i=0;i+k-2<eligible.length;i++){
        const p=eligible[i];if(pres.some(x=>x<p))continue;
        const bn=BigInt(p+1)*t*place(q),bd=BigInt(p)*QB,list=eligible.slice(i+1);
        const opt=(from,m)=>{let n=1n,d=1n;for(const x of list.slice(from).sort(rank).slice(0,m)){n*=place(x);d*=BigInt(x);}return[n,d];};
        const [mn,md]=opt(0,k-2);if(bn*mn*etD<=bd*md*etN)continue;
        const memo=new Map();
        function carry(s,j,remaining,n,d){
          if(remaining){
            const key=j*32+remaining;let b=memo.get(key);if(!b){b=opt(j,remaining);memo.set(key,b);}
            if(n*b[0]*etD<=d*b[1]*etN)return;
            for(let l=j;l<=list.length-remaining;l++)carry([...s,list[l]],l+1,remaining-1,n*place(list[l]),d*BigInt(list[l]));
            return;
          }
          if(n*etD<=d*etN||pres.some(x=>!s.includes(x)))return;
          if(low<15||high>19)throw Error("outside validated support window");
          largestPrime=Math.max(q,largestPrime);supports++;
          const qs=[...s,q],budget=n*100n**BigInt(k),scale=1000n;
          const vals=s.map(x=>{const existing=cache.get(x);if(existing)return existing;const r=[];let v=1n;for(let a=1;a<160;a++){const D=place(a);r.push({a,pow:v*BigInt(x),w:scale*v/D,block:BigInt(x)*D+BigInt(a),width:place(x)*D});v*=BigInt(x);}cache.set(x,r);return r;});
          const qpow=QB**BigInt(e),qblock=QB*place(e)+BigInt(e),qwidth=place(q)*place(e);
          function exps(at,W,N,C){
            if(at===s.length){const actual=N*qpow,code=C*qwidth+qblock;trials++;if(actual>maxN)maxN=actual;if(actual===code)fixed.push(String(actual));return;}
            for(const v of vals[at]){
              const w=W*v.w;
              if(w*100n**BigInt(s.length-at-1)*d>=budget){if(s[at]>=11||v.a>=100)break;continue;}
              exps(at+1,w,N*v.pow,C*v.width+v.block);
            }
          }
          exps(0,100n*etN/etD,1n,0n);
        }
        carry([p],0,k-2,bn,bd);
      }
    }
    out.push({k,supports,trials,maxN:String(maxN),largestPrime});
  }
  return {out,fixed};
}

function independentIntermediate(arity) {
  if(!Number.isInteger(arity)||arity<15||arity>19) throw Error("Choose an arity from 15 to 19");
  const exponent=arity-2, width=x=>10n ** BigInt(String(x).length), flags=new Uint8Array(1501);
  const primes=[];
  for(let i=2;i<=1500;i++) if(!flags[i]) {
    primes.push(i);
    for(let j=i*i;j<=1500;j+=i) flags[j]=1;
  }
  const gains=primes.map(p=>({p,P:BigInt(p),D:width(p)})).sort((a,b)=>Number(b.D*a.P-a.D*b.P)||b.p-a.p);
  const weights=new Map();
  for(const p of primes) {
    const P=BigInt(p), entries=[];
    let power=1n;
    for(let a=1;a<160;a++) {
      const weight=1000n*power/width(a);
      if(weight*width(a)!==1000n*power) throw Error("Nonintegral scaled weight");
      power*=P;
      entries.push({a,weight,power,code:P*width(a)+BigInt(a),width:width(p)*width(a)});
    }
    weights.set(p,entries.sort((x,y)=>x.weight<y.weight?-1:x.weight===y.weight?0:1));
  }
  let supports=0,trials=0,maxN=0n,largestPrime=0; const fixed=[];
  for(const q of primes.slice(arity-1)) {
    const Q=BigInt(q), Qe=Q**BigInt(exponent), coefficient=Qe*10n;
    if(Q**BigInt(exponent-1)*10n >= 15n*10n**BigInt(2*arity-2)*width(exponent))continue;
    const must=p=>(p===2&&exponent%2===0)||(p===5&&exponent%5===0);
    const may=p=>p!==2&&p!==5||must(p);
    for(const first of primes.filter(p=>p<q&&may(p)&&![2,5].some(t=>must(t)&&t<p))) {
      const take=arity-2, eligible=gains.filter(t=>first<t.p&&t.p<q&&may(t.p));
      if(eligible.length<take) continue;
      const gNum=[1n],gDen=[1n];
      for(const item of eligible){gNum.push(gNum.at(-1)*item.D);gDen.push(gDen.at(-1)*item.P);}
      const chosen=[first],initial=BigInt(first+1)*10n**BigInt(arity)*width(q)*width(exponent);
      function visit(at,left,n,d) {
        if(at+left>eligible.length) return;
        if(n*gNum[at+left]*gDen[at] <= d*gDen[at+left]*gNum[at]) return;
        if(left) {
          for(let i=at;i+left<=eligible.length;i++) {
            chosen.push(eligible[i].p);
            visit(i+1,left-1,n*eligible[i].D,d*eligible[i].P);
            chosen.pop();
          }
          return;
        }
        if([2,5].some(p=>must(p)&&!chosen.includes(p)))return;
        supports++;largestPrime=Math.max(largestPrime,q);
        const support=chosen.slice().sort((a,b)=>a-b);
        function assign(i,budget,N,C) {
          if(i===support.length) {
            trials++; const whole=N*Qe; const decoded=C*width(q)*width(exponent)+Q*width(exponent)+BigInt(exponent);
            if(whole>maxN)maxN=whole;
            if(whole===decoded)fixed.push(String(whole));
            return;
          }
          const rest=100n**BigInt(support.length-i-1);
          for(const item of weights.get(support[i])) {
            if(item.weight*rest>budget) break;
            assign(i+1,budget/item.weight,N*item.power,C*item.width+item.code);
          }
        }
        assign(0,(n*100n**BigInt(support.length)-1n)/d,1n,0n);
      }
      visit(0,take,initial,BigInt(first)*coefficient);
    }
  }
  return {k:arity,supports,trials,largestPrime,maxN:String(maxN),fixed};
}

const first = checkIntermediateDiagonal(16,19);
const second = [16,17,18,19].map(independentIntermediate);
for (const [i,x] of first.out.entries()) {
  const y = second[i];
  for (const key of Object.keys(x)) if (x[key] !== y[key]) throw Error("Independent comparison differs: "+key);
  if (y.fixed.length) throw Error("A fixed point needs review");
}
if(first.fixed.length) throw Error("A fixed point needs review");
console.log(JSON.stringify({out:first.out,fixed:first.fixed},null,2));
