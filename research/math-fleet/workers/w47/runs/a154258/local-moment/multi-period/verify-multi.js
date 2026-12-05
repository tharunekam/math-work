"use strict";
const fs=require("node:fs");

function invariant(ok,msg){if(!ok)throw new Error(msg)}
function gcdExact(u,v){while(v!==0n){const r=u%v;u=v;v=r}return u<0n?-u:u}
function fastPower(a,d,p){let v=1n;while(d){if(d&1n)v=v*a%p;a=a*a%p;d>>=1n}return v}
function checkPrimes(table){
 const verified=new Set(),periods=new Map(table.periods);
 function prime(p){
  const key=String(p);if(verified.has(key))return;
  if(p<100000n){invariant(p>=2n,"small prime");for(let h=2n;h*h<=p;h++)invariant(p%h!==0n,"small divisor")}
  else {const rows=table.lucas[key];invariant(Array.isArray(rows)&&rows.length>0,"missing prime");
    const seen=new Set();let factors=1n;for(const [qs,e,as] of rows){const q=BigInt(qs),a=BigInt(as);
     invariant(!seen.has(qs)&&q>=2n&&q<p&&Number.isInteger(e)&&e>=1&&a>=2n&&a<p,"factor bounds");seen.add(qs);
     prime(q);factors*=q**BigInt(e);
     invariant(fastPower(a,p-1n,p)===1n&&gcdExact(fastPower(a,(p-1n)/q,p)-1n,p)===1n,"Lucas tests");}
    invariant(factors===p-1n,"factorization");
  } verified.add(key);
 }
 return {prime,periods,verified};
}
function allowedRows(H,primes,rs,parityRule){
 const all=(1n<<BigInt(H))-1n,words=Array(H).fill(all);
 if(parityRule){let odd=0n;for(let j=0;j<H;j++)if(j%3!==0)odd|=1n<<BigInt(j);
  for(let i=0;i<H;i+=3)words[i]=odd}
 for(let k=0;k<primes.length;k++){
  const p=BigInt(primes[k]),res=BigInt(rs[k]);invariant(res>=0n&&res<p,"residue bound");
  let a=0n,b=1n;const f=[],key=new Map;
  for(let j=0;j<H;j++){f.push(a);const sq=a*a%p;key.set(sq,(key.get(sq)||0n)|(1n<<BigInt(j)));[a,b]=[b,(a+b)%p]}
  invariant(a===0n&&b===1n,"full period");
  for(let i=0;i<H;i++)words[i]&=~(key.get((res+p-f[i])%p)||0n);
 }
 return words;
}
function residueCounts(words,g){
 const G=Number(g),array=new Uint32Array(G*G);
 for(let i=0;i<words.length;i++){
  let w=words[i];for(let block=0;w;block+=32,w>>=32n){
   let mask=Number(w&0xffffffffn)>>>0;
   while(mask){const j=block+31-Math.clz32(mask&-mask);array[(i%G)*G+j%G]++;mask=(mask&(mask-1))>>>0}
  }
 }
 return array;
}
function sqrtFloor(n){let z=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(z+n/z)>>1n;if(y>=z)return z;z=y}}
function strictLogBounds(){
 const S=10n**30n,lo=sqrtFloor(5n*S*S)-2n*S,hi=lo+1n;let l=0n,h=0n;
 const ceil=(x,y)=>(x+y-1n)/y;const terms=32n;
 for(let i=0n;i<terms;i++){const n=2n*i+1n,den=n*S**n;
   l+=2n*lo**n*S/den;h+=ceil(2n*hi**n*S,den)}
 const m=2n*terms+1n;
 h+=ceil(2n*hi**m*S**3n,m*S**m*(S*S-hi*hi));
 return {S,l,h};
}
function verifyMulti(base,cert,table,extra){
 const nodes={...table.lucas};for(const [p,v] of Object.entries(extra))if(!nodes[p])nodes[p]=v.map(z=>[String(z.prime),z.exponent,String(z.base)]);
 table={...table,lucas:nodes};
 invariant(base.parity===cert.parity && base.period===cert.basePeriod && base.period%3===0,"base parity and period");
 const check=checkPrimes(table),rows=allowedRows(base.period,base.primes,base.residues,true),G=cert.projection;
 const mass=Array.from(residueCounts(rows,G),BigInt),active=[];
 for(let t=0;t<mass.length;t++)if(mass[t])active.push(t);
 invariant(mass.reduce((a,b)=>a+b)===BigInt(base.C),"wrong full base");
 const used=new Map(base.primes.map((p,i)=>[p,BigInt(base.residues[i])]));
 invariant(used.size===base.primes.length&&used.get('2')===BigInt(cert.parity),"base primes/parity");
 for(const p of used.keys())check.prime(BigInt(p));
 const L=BigInt(base.period);let T=L,C=BigInt(base.C);
 for(const v of cert.blocks){const U=BigInt(v.U),g=gcdExact(T,U);invariant(g===BigInt(v.g)&&gcdExact(U,L)===g&&G%Number(g)===0,"CRT projection");
  for(const [p,t,r]of v.primes){invariant(!used.has(p)&&check.periods.get(p)===t&&v.U%t===0,"prime membership");check.prime(BigInt(p));used.set(p,BigInt(r))}
  const selected=v.primes;
  const B=residueCounts(allowedRows(v.U,selected.map(x=>x[0]),selected.map(x=>x[2]),false),g);
  const mod=Number(g);C=0n;for(const idx of active){mass[idx]*=BigInt(B[(Math.floor(idx/G)%mod)*mod+(idx%G)%mod]);C+=mass[idx]}
  T=T/g*U;invariant(C===BigInt(v.C)&&T===BigInt(v.T),"lifted count");
 }
 invariant(T===BigInt(cert.final.period)&&C===BigInt(cert.final.count),"final period/count");
 const r=BigInt(cert.final.residue);let M=1n,phi=1n;
 for(const [p,v]of used){const q=BigInt(p);invariant(r%q===v,"CRT residue");M*=q;phi*=q-1n}
 invariant(M===BigInt(cert.final.modulus)&&r>=0n&&r<M,"CRT product");
 const N=C*M,D=2n*T*T*phi,H=gcdExact(N,D),A=N/H,B=D/H;
 invariant(A===BigInt(cert.final.weight_numerator)&&B===BigInt(cert.final.weight_denominator),"rational factor");
 const {l,h,S}=strictLogBounds(),unit=10n**9n;
 const low=A*unit*S*S/(B*h*h),high=(A*unit*S*S+B*l*l-1n)/(B*l*l);
 return {parity:cert.parity,basePairs:base.C,blocks:cert.blocks.length,distinctModulusPrimes:used.size,certifiedDistinctPrimeNodes:check.verified.size,
 period:String(T),indexPairs:String(T*T),eligiblePairs:String(C),modulusDigits:String(M).length,logPhiLowerScaled:String(l),logPhiUpperScaled:String(h),logScale:String(S),
 kappaFloor: Number(low),kappaCeiling:Number(high),denominator:1000000000};
}
if(require.main===module){
 const [base,cert,periods,lucas]=process.argv.slice(2);
 const read=path=>JSON.parse(fs.readFileSync(path,"utf8"));
 console.log(JSON.stringify(verifyMulti(read(base).initial,read(cert),read(periods),read(lucas)),null,2));
}
