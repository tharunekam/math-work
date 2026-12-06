function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function isPrime(n){if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true;}
function fibPair(n,p){if(!n)return [0,1];const [a,b]=fibPair(Math.floor(n/2),p),c=a*((2*b+p-a)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d];}
function setup(T,cap,filter=null){
 const ps=[];for(let p=3;p<=cap;p+=2){if(!isPrime(p)||(filter&&!filter.includes(p)))continue;const [a,b]=fibPair(T,p);if(a===0&&b===1)ps.push(p);}
 const W=Math.ceil(T/32),mask=[new Uint32Array(W),new Uint32Array(W)];
 for(let t=0;t<T;t++)mask[+(t%3!==0)][t>>>5]|=1<<(t&31);
 const tables=ps.map(p=>{const f=[],bits=new Map;let x=0,y=1;for(let t=0;t<T;t++){
   f.push(x);const sq=x*x%p;let a=bits.get(sq);if(!a){a=new Uint32Array(W);bits.set(sq,a);}a[t>>>5]|=1<<(t&31);[x,y]=[y,(x+y)%p];}
   if(x||y!==1)throw Error('period');return {p,f,bits};
 });
 return {T,W,ps,mask,tables};
}
function count32(x){x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function count(data,k,b,requireOddShift=false){
 const {T,W,mask,tables}=data;const npar=+(b%3!==0),res=tables.map(q=>(q.f[(12*k)%T]+q.f[b%T]**2)%q.p);
 let good=0,odd=0;const temp=new Uint32Array(W);
 for(let s=0;s<T;s++){if(requireOddShift&&npar&&s%3===0)continue;const tpar=npar^+(s%3!==0)^1;temp.set(mask[tpar]);odd+=tpar?2*T/3:T/3;
   for(let i=0;i<tables.length;i++){const q=tables[i],m=q.bits.get((res[i]+q.p-q.f[s])%q.p);if(m)for(let w=0;w<W;w++)temp[w]&=~m[w];}
   for(let w=0;w<W;w++)good+=count32(temp[w]);
 }
 return {k,b,good,odd,certified:odd-good,composite_fraction:1-good/odd};
}

function extraTables(T,k,b,ps){
 let scale=1n,E=1n,used=[];for(const p of ps){
  let f=[],x=0,y=1;do{f.push(x);[x,y]=[y,(x+y)%p];}while(x||y!==1);
  const P=f.length,g=gcd(T,P),e=P/g;
  if(e===1||used.some(t=>gcd(t.e,e)!==1))throw Error('non-coprime extension periods '+p);
  const arr=Array(g*g).fill(e*e);
  const n=(f[(12*k)%P]+f[b%P]**2)%p;
  for(let i=0;i<P;i++)for(let j=0;j<P;j++)if((f[i]+f[j]**2)%p===n)arr[(i%g)*g+j%g]--;
  const weights=arr.map(BigInt);scale*=BigInt(e*e);E*=BigInt(e);used.push({p,P,e,g,weight:weights});
 }
 return {used,scale,E};
}
function extended(data,k,b,ps,requireOddShift=false){
 const {T,W,mask,tables}=data;const npar=+(b%3!==0),res=tables.map(q=>(q.f[(12*k)%T]+q.f[b%T]**2)%q.p);
 const {used,scale,E}=extraTables(T,k,b,ps);let good=0n,baseGood=0,odd=0;
 const temp=new Uint32Array(W);
 for(let s=0;s<T;s++){if(requireOddShift&&npar&&s%3===0)continue;const tpar=npar^+(s%3!==0)^1;temp.set(mask[tpar]);odd+=tpar?2*T/3:T/3;
   for(let i=0;i<tables.length;i++){const q=tables[i],m=q.bits.get((res[i]+q.p-q.f[s])%q.p);if(m)for(let w=0;w<W;w++)temp[w]&=~m[w];}
   const pre=used.map(q=>q.weight.slice((s%q.g)*q.g,(s%q.g+1)*q.g));
   for(let w=0;w<W;w++){let a=temp[w];while(a){const bit=(a&-a)>>>0,t=(w<<5)+31-Math.clz32(bit);a=(a&~bit)>>>0;baseGood++;
        let weight=1n;for(let i=0;i<used.length;i++)weight*=pre[i][t%used[i].g];good+=weight;
   }}
 }
 const den=BigInt(odd)*scale;
 return {k,b,base_primes:data.ps,added:used.map(({p,P,g,e})=>({p,P,g,e})),period:String(BigInt(T)*E),base_good:baseGood,base_odd:odd,good:String(good),odd:String(den),certified:String(den-good),composite_fraction:Number(den-good)/Number(den)};
}
const base=setup(5040,10000);
const k=202,b=616;
const oeis=process.argv.includes('--oeis');
const result=extended(base,k,b,[37,43,47,53,59,67,73,79,97,101],oeis);
const expected=oeis?["231927800198855703297333120","1222907779531883319114240000"]:["288693664379973049204402560","1528634724414854148892800000"];
if(result.good!==expected[0]||result.odd!==expected[1])throw Error("final counts");
const independent=[];
for(const [prime,extension] of [[47,2],[53,3]]){
 const prediction=extended(base,k,b,[prime],oeis);
 const expanded=count(setup(5040*extension,10000,[...base.ps,prime]),k,b,oeis);
 if(BigInt(prediction.good)!==BigInt(expanded.good)||BigInt(prediction.odd)!==BigInt(expanded.odd))throw Error("explicit expansion");
 independent.push({q:prime,e:extension,good:expanded.good,odd:expanded.odd});
}
console.log(JSON.stringify({base:count(base,k,b,oeis),extended:result,independent},null,2));
