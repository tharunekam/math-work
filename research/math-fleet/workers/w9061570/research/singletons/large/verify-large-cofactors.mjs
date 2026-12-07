import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import montgomeryFermat from "../../montgomery_fermat.mjs";
function enumerateEligiblePrefixes(limit, visit) {
  const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a;};
  const small=Math.floor(Math.sqrt(limit))+1,spf=new Uint32Array(small+1);
  for(let i=2;i<=small;i++)if(!spf[i]){spf[i]=i;if(i*i<=small)for(let j=i*i;j<=small;j+=i)if(!spf[j])spf[j]=i;}
  const smallFactors=n=>{const out=[];while(n>1){const p=spf[n];let k=0;do{n/=p;k++;}while(n%p===0);out.push([p,k]);}return out;};
  const upper=Math.floor(limit/6561)+1,marks=new Uint8Array((upper>>4)+1);
  for(let p=3;p*p<=upper;p+=2)if((marks[p>>4]&(1<<((p>>1)&7)))===0)
    for(let j=p*p;j<=upper;j+=2*p) marks[j>>4]|=1<<((j>>1)&7);
  const primeBlocks=[new Uint32Array(65536)];let count=0;
  for(let p=3;p<=upper;p+=2)if(p!==5&&(marks[p>>4]&(1<<((p>>1)&7)))===0){
    if(count===primeBlocks.length*65536)primeBlocks.push(new Uint32Array(65536));
    primeBlocks[count>>16][count&65535]=p;count++;
  }
  let seeds=0,visited=0,valid=0;
  const encode=fs=>{let s="";for(const [p,a]of fs)s+=String(p)+String(a);return s;};
  function scan(F,fs,gain,first){
    visited++;
    const s=encode(fs);
    if(s.length<=String(F).length){
      const C=Number(s),D=F-10;
      if(10*C<D&&D<=100*C&&gcd(10*C,D)===1){
        valid++; visit(F,C,fs);
      }
    }
    if(gain<=10**(fs.length+2))return;
    const max=Math.floor(limit/F);
    if(max>upper)throw Error("incomplete prime sieve");
    for(let i=first;i<count;i++){
      const p=primeBlocks[i>>16][i&65535];if(p>max)break;
      if(F%p===0)continue;
      let j=0;while(j<fs.length&&fs[j][0]<p)j++;
      fs.splice(j,0,[p,1]);scan(F*p,fs,gain,i+1);fs.splice(j,1);
    }
  }
  for(let b=1;b*b*b<=limit;b+=2){
    if(b%5===0)continue;
    const bf=smallFactors(b);
    if(bf.some(x=>x[1]>1))continue;
    const cube=b*b*b;
    for(let a=1;a*a*cube<=limit;a+=2){
      if(a%5===0)continue;
      const F=a*a*cube,fs=smallFactors(a);
      for(const q of fs)q[1]*=2;
      for(const [p]of bf){const entry=fs.find(x=>x[0]===p);if(entry)entry[1]+=3;else fs.push([p,3]);}
      let rad=1;for(const [p]of fs)rad*=p;
      const gain=F/rad;
      if(gain<=10**(fs.length+1))continue;
      seeds++;fs.sort((x,y)=>x[0]-y[0]);scan(F,fs,gain,0);
    }
  }
  return {limit,seeds,visited,valid,prime_list_limit:upper,prime_count_without_2_5:count};
}

function boundedLengthCandidates(limit, lower, maximumLength) {
  const stride=Math.ceil(Math.sqrt(maximumLength+1));
  const mul=(a,b,m)=>(((a*Math.floor(b/65536))%m)*65536+a*(b%65536))%m;
  if(131072*limit>Number.MAX_SAFE_INTEGER || limit*(limit/65536)>Number.MAX_SAFE_INTEGER)throw Error("unsafe modular word size");
  const inv=(a,m)=>{let r=m,s=a,x=0,y=1;while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}if(r!==1)throw Error("nonunit");return (x%m+m)%m;};
  function power(a,e,m){let v=1;while(e){if(e%2)v=mul(v,a,m);a=mul(a,a,m);e=Math.floor(e/2);}return v;}
  const rows=[];let slab=0;
  function visit(F,C,fs){
    if(F<=lower) return;
    slab++;
    const m=F-10, target=m-inv(10*C%m,m), baby=new Map();
    let v=1,cycle=0;
    for(let j=0;j<stride;j++){
      baby.set(v,j);v=v*10%m;
      if(v===1){cycle=j+1;break;}
    }
    function hit(L){
      if(L<1||L>maximumLength)return;
      if(power(10,L,m)!==target)throw Error("incorrect discrete logarithm");
      rows.push({F,C,L,largest_prefix_prime:fs[fs.length-1][0]});
    }
    if(cycle){
      const offset=baby.get(target);
      if(offset!==undefined)for(let L=offset;L<=maximumLength;L+=cycle)hit(L);
      return;
    }
    const step=inv(v,m);
    let giant=target;
    for(let i=0;i*stride<=maximumLength;i++){
      const j=baby.get(giant);
      if(j!==undefined)hit(i*stride+j);
      giant=mul(giant,step,m);
    }
  }
  const summary=enumerateEligiblePrefixes(limit,visit);
  rows.sort((a,b)=>a.L-b.L||a.F-b.F);
  return {limit,lower,maximumLength,slab,total_visited:summary.visited,total_eligible:summary.valid,rows};
}

function independentCofactors(cap,lower) {
  const smallLimit=Math.max(Math.floor(Math.sqrt(cap)),Math.floor(cap/6561))+1;
  const composite=new Uint8Array(smallLimit+1),primes=[];
  for(let n=2;n<=smallLimit;n++){
    if(composite[n]) continue;
    if(n!==2&&n!==5)primes.push(n);
    if(n*n<=smallLimit)for(let t=n*n;t<=smallLimit;t+=n)composite[t]=1;
  }
  const gcd=(x,y)=>{while(y){let r=x%y;x=y;y=r;}return x;},answer=[];
  function emit(product,blocks){
    if(product<=lower)return;
    let raw=blocks.slice().sort((x,y)=>x[0]-y[0]).map(r=>String(r[0])+r[1]).join("");
    if(raw.length>String(cap).length)return;
    const C=Number(raw),d=product-10;
    if(10*C<d&&d<=100*C&&gcd(d,10*C)===1)answer.push([product,C]);
  }
  function singletons(product,blocks,gain,start){
    emit(product,blocks);
    if(gain<=10**(blocks.length+2))return;
    for(let i=start;i<primes.length;i++){const p=primes[i];if(p>Math.floor(cap/product))break;
      if(product%p===0)continue;
      blocks.push([p,1]);singletons(product*p,blocks,gain,i+1);blocks.pop();
    }
  }
  function powers(product,rad,blocks,start){
    const gain=product/rad;
    if(gain>10**(blocks.length+1))singletons(product,blocks,gain,0);
    for(let i=start;i<primes.length;i++){const p=primes[i];if(p*p>Math.floor(cap/product))break;
      let v=product*p*p;
      for(let a=2;v<=cap;a++){
        blocks.push([p,a]);powers(v,rad*p,blocks,i+1);blocks.pop();
        if(v>Math.floor(cap/p))break;v*=p;
      }
    }
  }
  powers(1,1,[],0);
  return answer.sort((x,y)=>x[0]-y[0]);
}
function reverseLengthSearch(F,C,N) {
  const d=BigInt(F-10), c=10n*BigInt(C)%d;
  const step=Math.max(2,Math.floor(Math.sqrt(N)/2));
  let giant=1n;
  for(let j=0;j<step;j++)giant=giant*10n%d;
  const spaced=new Map();
  let x=c;
  for(let i=0;i*step<=N;i++){
    const got=spaced.get(x);
    if(got)got.push(i);else spaced.set(x,[i]);
    x=x*giant%d;
  }
  let t=d-1n;
  const inv10=(d*(10n-(d%10n===1n?1n:d%10n===3n?7n:d%10n===7n?3n:9n))+1n)/10n;
  if(10n*inv10%d!==1n)throw Error("inverse invariant");
  const result=[];
  for(let j=0;j<step;j++){
    for(const i of spaced.get(t)||[]){const l=i*step+j;if(l>0&&l<=N)result.push(l);}
    t=t*inv10%d;
  }
  return result.sort((a,b)=>a-b);
}
const data=JSON.parse(readFileSync(new URL("./large-cofactor-131072.json",import.meta.url),"utf8"));
const {cofactor_gt:lower,cofactor_le:limit,terminal_digits_le:max}=data.scope;
const a=boundedLengthCandidates(limit,lower,max);
const other=independentCofactors(limit,lower);
const b=[];
for(const [F,C] of other)for(const L of reverseLengthSearch(F,C,max))b.push([F,C,L]);
b.sort((x,y)=>x[2]-y[2]||x[0]-y[0]);
const key=r=>[r.F,r.C,r.L];
if(a.slab!==other.length||a.slab!==data.eligible_slab||a.total_visited!==data.total_configurations_upto_limit || JSON.stringify(a.rows.map(key))!==JSON.stringify(b)||JSON.stringify(b)!==JSON.stringify(data.rows.map(key)))throw Error("two independent censuses differ");
for(const row of data.rows){
  const d=BigInt(row.F)-10n, p10=10n**BigInt(row.L), z=10n*BigInt(row.C)*p10+1n;
  if(z%d)throw Error("quotient not integral");
  const q=z/d;
  if(q>=p10||10n*q<p10||q<=BigInt(row.largest_prefix_prime))throw Error("inadmissible terminal");
  let prod=1n,text="",last=1;
  for(const [p,k] of row.factors){
    if(p<=last||k<1)throw Error("unordered factorization");
    for(let t=2;t*t<=p;t++)if(p%t===0)throw Error("nonprime prefix");
    prod*=BigInt(p)**BigInt(k);text+=String(p)+String(k);last=p;
  }
  if(prod!==BigInt(row.F)||text!==String(row.C)||last!==row.largest_prefix_prime)throw Error("prefix identity failed");
  if(row.proper_factor){const p=BigInt(row.proper_factor);if(p<=1n||p>=q||q%p)throw Error("false proper divisor");}
}
const withoutFactors=data.rows.filter(x=>!x.proper_factor).map(key);
if(JSON.stringify(withoutFactors)!==JSON.stringify(data.full_fermat.map(key))||data.unresolved_lengths.length||data.proved_slab_through!==max)throw Error("missing compositeness coverage");
for(const entry of data.full_fermat){
  const raw=readFileSync(new URL("./"+entry.path,import.meta.url),"utf8");
  if(createHash("sha1").update("blob "+Buffer.byteLength(raw)+"\0").update(raw).digest("hex")!==entry.sha)throw Error("Fermat certificate source hash mismatch");
  const v=JSON.parse(raw),q=(10n*BigInt(entry.C)*10n**BigInt(entry.L)+1n)/BigInt(entry.F-10);
  if(!v.complete||v.fermat_pass!==false||v.fermat_base!==2||v.input.F!==entry.F||v.input.C!==entry.C||v.input.length!==entry.L||v.total_bits!==(q-1n).toString(2).length||v.bits_completed!==v.total_bits||BigInt(v.residue)<=1n||BigInt(v.residue)>=q)throw Error("incomplete Fermat certificate");
  if(process.argv.includes("--replay-fermat")){
    let result=null;
    do{result=montgomeryFermat(v.input,result,60000);}while(!result.complete);
    if(result.residue!==v.residue||result.fermat_pass!==false)throw Error("full modular remainder changed");
  }
}
console.log(JSON.stringify({eligible:a.slab,integral:b.length,proved_composite:data.rows.filter(x=>x.proper_factor).length+data.full_fermat.length,remaining:data.unresolved_lengths}));
