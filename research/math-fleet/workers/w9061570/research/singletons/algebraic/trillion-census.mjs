import { readFileSync } from "node:fs";
function classifyCoefficients(limit) {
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
  const powerful=new Set();
  const codeMax=Math.floor(limit/10);
  for(let b=1;b*b*b<=codeMax;b+=2){
    if(b%5===0||smallFactors(b).some(x=>x[1]>1))continue;
    const cube=b*b*b;
    for(let a=1;a*a*cube<=codeMax;a+=2)if(a%5)powerful.add(a*a*cube);
  }
  const exceptions=[];let seeds=0,visited=0,valid=0;
  const encode=fs=>{let s="";for(const [p,a]of fs)s+=String(p)+String(a);return s;};
  function scan(F,fs,gain,first){
    visited++;
    const s=encode(fs);
    if(s.length<=String(F).length){
      const C=Number(s),D=F-10;
      if(10*C<D&&D<=100*C&&gcd(10*C,D)===1){
        valid++;let v=C,v2=0,v5=0;
        while(v%2===0){v/=2;v2++;}while(v%5===0){v/=5;v5++;}
        if(powerful.has(v)){
          const ex=[];let content=Math.abs(v2-v5),r=v;
          for(let p=3;p*p<=r;p+=2)if(r%p===0){let k=0;do{r/=p;k++;}while(r%p===0);ex.push([p,k]);content=gcd(content,k);}
          if(r>1){ex.push([r,1]);content=1;}
          if(ex.some(x=>x[1]===1))throw Error("incorrect powerful core");
          exceptions.push({F,C,content,v2,v5,odd_primes:ex});
        }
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
  return {limit,seeds,visited,valid,prime_list_limit:upper,prime_count_without_2_5:count,coefficient_powerful_cores:powerful.size,exceptions:exceptions.sort((a,b)=>a.F-b.F)};
}
function parsePowerfulCodes(limit) {
  const cap=Math.floor((limit-11)/10),gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
  const upper=Math.floor(Math.cbrt(cap))+2, squarefree=new Uint8Array(upper+1).fill(1);
  for (let i=2;i*i<=upper;i++)for(let z=i*i;z<=upper;z+=i*i)squarefree[z]=0;
  const pcache=new Map(), cacheLimit=500000;
  const prime=p=>{
    if(p<3||!(p%2)||p%5===0)return false;
    if(pcache.has(p))return pcache.get(p);
    let yes=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){yes=false;break;}
    if(pcache.size>=cacheLimit)pcache.clear();pcache.set(p,yes);return yes;
  };
  const rows=[];let codes=0;
  function parse(C){
    const raw=String(C),end=raw.length,upperF=Math.min(limit,100*C+10);
    if(end<2)return;
    function descend(at,F,previous){
      if(at===end){
        const D=F-10;
        if(D>10*C&&D<=100*C&&gcd(10*C,D)===1)rows.push([F,C]);return;
      }
      if(raw[at]==="0")return;
      let p=0;
      for(let j=at;j<end-1;j++){
        p=10*p+raw.charCodeAt(j)-48;
        if(p>Math.floor(upperF/F))break;
        if(p<=previous||raw[j+1]==="0"||!prime(p))continue;
        let e=0;
        for(let k=j+1;k<end;k++){
          e=10*e+raw.charCodeAt(k)-48;
          if(e>Math.ceil(Math.log2(upperF))+1)break;
          let v=F,okay=true;
          for(let m=0;m<e;m++){if(v>Math.floor(upperF/p)){okay=false;break;}v*=p;}
          if(!okay)break;
          if(end-k===2)continue;
          descend(k+1,v,p);
        }
      }
    }
    descend(0,1,1);
  }
  for(let t=1;t<=cap;t*=2)for(let w=t;w<=cap;w*=5){
    for(let b=1;b*b*b<=Math.floor(cap/w);b+=2){
      if(b%5===0||!squarefree[b])continue;
      const base=w*b*b*b;
      for(let a=1;a*a<=Math.floor(cap/base);a+=2){
        if(a%5===0)continue;
        codes++;parse(a*a*base);
      }
    }
  }
  rows.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);return {limit,codes,rows};
}
const expected=JSON.parse(readFileSync(new URL("./trillion-receipt.json",import.meta.url),"utf8"));
const a=classifyCoefficients(expected.limit), b=parsePowerfulCodes(expected.limit);
if(a.valid!==expected.cofactor_first.eligible || a.visited!==expected.cofactor_first.enumerated || a.seeds!==expected.cofactor_first.powerful_seeds || b.codes!==expected.code_first.candidate_codes)throw Error("enumeration count differs");
if(JSON.stringify(a.exceptions)!==JSON.stringify(expected.no_simple_prime)||JSON.stringify(a.exceptions.map(r=>[r.F,r.C]))!==JSON.stringify(b.rows))throw Error("exception lists differ");
const mexp=(a,e,m)=>{let v=1n;for(const c of e.toString(2)){v=v*v%m;if(c==="1")v=v*a%m;}return v;};
const residual=a.exceptions.filter(r=>r.content!==1);
if(residual.length!==expected.nonprimitive_modular_obstructions.length)throw Error("incomplete obstruction certificates");
for(const row of residual){const w=expected.nonprimitive_modular_obstructions.find(z=>z.F===row.F&&z.C===row.C);if(!w)throw Error("missing modular certificate");const m=BigInt(w.m), h=BigInt(w.h), y=BigInt(w.y);if((BigInt(row.F)-10n)%m || (10n*BigInt(row.C)*y+1n)%m || mexp(10n,h,m)!==1n || mexp(y,h,m)!==BigInt(w.yh) || w.yh===1)throw Error("unsound modular certificate");}
console.log(JSON.stringify({configurations:a.visited,eligible:a.valid,codes:b.codes,exceptional_codes:b.rows.length,obstructions:residual.length}));
