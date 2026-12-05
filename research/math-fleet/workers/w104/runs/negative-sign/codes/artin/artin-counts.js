function quarticCensus(m) {
    const q=2**m, n=q-1;
    function rem(a,b) {
        while (a && 32-Math.clz32(a)>=32-Math.clz32(b)) a^=b<<(Math.clz32(b)-Math.clz32(a));
        return a;
    }
    function gcd(a,b) {
        while(b){const r=rem(a,b);a=b;b=r;}return a;
    }
    function binmul(a,b,mod) {
        let x=0;
        while(b){if(b&1)x^=a;b>>=1;a<<=1;if(a&q)a^=mod;}
        return x;
    }
    let mod=q+1;
    for (;;mod+=2) {
        const X=rem(2,mod);
        let v=X, ok=true;
        for (let i=1;i<=m;i++) {
            v=binmul(v,v,mod);
            if(i<=m/2 && gcd(v^X,mod)!=1){ok=false;break;}
        }
        if(ok && v===X)break;
    }
    const factors=[];
    let r=n;
    for(let p=2;p*p<=r;p++)if(r%p===0){
        factors.push(p);while(r%p===0)r/=p;
    }
    if(r>1)factors.push(r);
    function pow(a,k) {
        let y=1;while(k){if(k&1)y=binmul(y,a,mod);k>>=1;if(k)a=binmul(a,a,mod);}return y;
    }
    let g=1;
    while(factors.some(p=>pow(g,n/p)===1))g++;
    const exp=new Uint32Array(2*n),log=new Uint32Array(q);
    let v=1;
    for(let j=0;j<n;j++){exp[j]=exp[n+j]=v;log[v]=j;v=binmul(v,g,mod);}
    function mul(x,y){return x&&y?exp[log[x]+log[y]]:0;}
    function inv(x){return exp[n-log[x]];}
    function square4(v,f) {
        let x=[mul(v[0],v[0]),0,mul(v[1],v[1]),0,mul(v[2],v[2]),0,mul(v[3],v[3])];
        for(let j=6;j>=4;j--){
            const z=x[j];if(!z)continue;
            for(let k=0;k<4;k++)x[j-4+k]^=mul(z,f[k]);
        }
        return x.slice(0,4);
    }
    function trim(x){while(x.length && !x[x.length-1])x.pop();return x;}
    function gcdDegree(f,v){
        let b=trim([v[0],v[1]^1,v[2],v[3]]),a=f.slice();
        while(b.length){
            let ib=inv(b[b.length-1]);
            while(a.length>=b.length){
                let c=mul(a[a.length-1],ib),offset=a.length-b.length;
                for(let j=0;j<b.length;j++)a[offset+j]^=mul(c,b[j]);
                trim(a);
            }
            [a,b]=[b,a];
        }
        return a.length-1;
    }
    let totals=[0,0,0,0,0],zeroSplit=0;
    for(let s=1;s<q;s++){
        const f=[s^1^inv(s),s^1,s,1,1];
        let v=[0,1,0,0];
        for(let i=0;i<m;i++)v=square4(v,f);
        const k=gcdDegree(f,v);
        if(k===4){totals[0]++;if(!f[0])zeroSplit++;}
        else if(k===2)totals[1]++;
        else if(k===1)totals[3]++;
        else if(k===0){
            for(let i=0;i<m;i++)v=square4(v,f);
            const j=gcdDegree(f,v);
            if(j===4)totals[2]++;
            else if(j===0)totals[4]++;
            else throw Error('bad quadratic pattern '+j);
        }else throw Error('quartic branch error');
    }
    return {m,mod,types:totals,zeroSplit,A4:(q-1)*(totals[0]-zeroSplit)};
}

const factors = {
  sign: [1, 0, 2, 2, 4, 0, 8],
  standard: [1, 0, 1, 0, 2, 0, 8],
  signed_standard: [1, -1, 1, -1, 0, -2, 6, -8, 12, -8, 0, -16, 32, -64, 128],
  pairing: [1, 0, -1, 2, -2, 0, 8]
};
const characters = {
  sign: [1, -1, 1, 1, -1],
  standard: [3, 1, -1, 0, -1],
  signed_standard: [3, -1, -1, 0, 1],
  pairing: [2, 0, 2, -1, 0]
};
function characterSum(row, name) {
  const chi = characters[name], even = row.m % 2 === 0;
  const regular = row.types.reduce((s, n, i) => s + n * chi[i], 0);
  const zero = name === "sign" ? (even ? 1 : -1) : 0;
  const infinity = even ? (chi[0] + chi[1]) / 2 : (chi[1] + chi[2]) / 2;
  return regular + zero + infinity;
}
function logarithmicCoefficients(polynomial, m) {
  const L = polynomial.map(BigInt), sums = [0n];
  for (let k = 1; k <= m; k++) {
    let value = BigInt(k) * (L[k] || 0n);
    for (let j = 1; j < k && j < L.length; j++) value -= L[j] * sums[k - j];
    sums.push(value);
  }
  return sums;
}
function weight37(m) {
  const q = 2n ** BigInt(m);
  let count = q + 1n;
  for (const [name, L] of Object.entries(factors))
    count += BigInt(characters[name][0]) * logarithmicCoefficients(L, m)[m];
  const adjusted = count - (m % 2 === 0 ? 14n : 0n) - (m % 6 === 0 ? 48n : 0n);
  const numerator = (q - 1n) * adjusted;
  if (numerator < 0n || numerator % 24n) throw Error("nonintegral code count");
  return {curve: count, A4: numerator / 24n};
}
function weight35(m) {
  const L = [[[1,0,2],1],[[1,-2,2],3],[[1,-1,2],2],[[1,2,2],1],[[1,1,0,2,4],3]];
  const q = 2n ** BigInt(m);
  let count = q + 1n;
  for (const [factor, degree] of L)
    count += BigInt(degree) * logarithmicCoefficients(factor, m)[m];
  const adjusted = count - (m % 2 === 0 ? 12n : 0n) - (m % 3 === 0 ? 24n : 0n);
  const numerator = (q - 1n) * adjusted;
  if (numerator < 0n || numerator % 24n) throw Error("nonintegral (3,5) code count");
  return {curve: count, A4: numerator / 24n};
}
function checkRows(rows) {
  const direct37 = [0,0,7,0,0,630,889,1020,11242,30690,157619,663390,2129660,13991082,50166277];
  const direct35 = [0,0,7,30,0,63,0,2550,9709,51150,180136,692055,2981524,10780014,45578897];
  for (const [name, L] of Object.entries(factors)) {
    const observed = rows.map(row => BigInt(characterSum(row, name)));
    const computed = logarithmicCoefficients(L, rows.length).slice(1);
    if (observed.some((v,i) => v !== computed[i])) throw Error("unexpected character sum: " + name);
    const recovered = [1n];
    for (let i = 1; i < L.length && i <= rows.length; i++) {
      let num = 0n;
      for (let j = 1; j <= i; j++) num += recovered[i-j] * observed[j-1];
      if (num % BigInt(i)) throw Error("nonintegral Artin coefficient");
      recovered.push(num / BigInt(i));
      if (recovered[i] !== BigInt(L[i])) throw Error("Artin numerator mismatch");
    }
  }
  for (const row of rows) {
    const exact = weight37(row.m).A4, benchmark = weight35(row.m).A4;
    if (BigInt(row.A4) !== exact) throw Error("quartic census mismatch");
    if (row.m <= direct37.length &&
        (exact !== BigInt(direct37[row.m - 1]) || benchmark !== BigInt(direct35[row.m - 1])))
      throw Error("independent syndrome census mismatch");
  }
}

function coefficients35(weights) {
  const sums = [0n], L = [1n];
  for (let m = 1; m <= 13; m++) {
    const q = 2n ** BigInt(m), scaled = 24n * BigInt(weights[m-1]);
    if (scaled % (q-1n)) throw Error("nonintegral curve count");
    const count = scaled/(q-1n) + (m%2===0 ? 12n:0n) + (m%3===0 ? 24n:0n);
    sums.push(count-q-1n);
    let n = 0n;
    for (let i=1; i<=m;i++) n += L[m-i]*sums[i];
    if (n%BigInt(m)) throw Error("nonintegral L coefficient");
    L.push(n/BigInt(m));
  }
  for (let k=14;k<=26;k++) L.push(2n**BigInt(k-13)*L[26-k]);
  return L;
}
function product35() {
  const source=[[[1,0,2],1],[[1,-2,2],3],[[1,-1,2],2],[[1,2,2],1],[[1,1,0,2,4],3]];
  let L=[1n];
  for (const [factor, mult] of source) for (let i=0;i<mult;i++) {
    const a=Array(L.length+factor.length-1).fill(0n);
    for (let j=0;j<L.length;j++) for (let k=0;k<factor.length;k++) a[j+k]+=L[j]*BigInt(factor[k]);
    L=a;
  }
  return L;
}
function run(args) {
  const [mode="verify",arg="17"]=args;
  const m=Number(arg);
  if (!Number.isSafeInteger(m)||m<1) throw Error("positive integer degree required");
  if(mode==="evaluate") {
    console.log(JSON.stringify({m,code35:weight35(m),code37:weight37(m)},(_,x)=>typeof x==="bigint"?String(x):x,2));
    return;
  }
  if(mode!=="verify" || m>17) throw Error("verify requires 1 through 17");
  const known=[0,0,7,30,0,63,0,2550,9709,51150,180136,692055,2981524];
  const L=coefficients35(known), product=product35();
  if(L.some((x,i)=>x!==product[i])) throw Error("(3,5) factorization");
  const rows=Array.from({length:m},(_,i)=>quarticCensus(i+1));
  checkRows(rows);
  console.log(JSON.stringify({rows,factors37:factors,L35:L.map(String),verified:true},null,2));
}
if (typeof require !== "undefined" && require.main === module) run(process.argv.slice(2));
