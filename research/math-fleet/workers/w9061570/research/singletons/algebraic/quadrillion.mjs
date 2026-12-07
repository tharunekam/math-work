import {readFileSync} from "node:fs";
function parseCyclotomicCodes(limit) {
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
  const seen=new Set();
  const test=C=>{if(!seen.has(C)){seen.add(C);codes++;parse(C);}};
  const oddPrime=e=>{for(let i=2;i*i<=e;i++)if(e%i===0)return false;return e>=3;};
  for(let t=1;t<=cap;t*=10){
    const max=Math.floor(cap/t);
    for(let d=3;d<=Math.floor(Math.log2(max));d+=2){
      if(!oddPrime(d))continue;
      for(let a=2;;a++){
        let v=1;for(let i=0;i<d;i++){if(v>Math.floor(max/a)){v=max+1;break;}v*=a;}
        if(v>max)break;
        if(a%10!==0)test(t*v);
      }
    }
    for(const c of [4,25]){
      if(max<c)continue;
      const h=Math.floor(max/c);
      for(let a=1;;a++){
        const a2=a*a;if(a2>Math.floor(h/a2))break;
        const v=c*a2*a2;
        if(v%10!==0)test(t*v);
      }
    }
    test(t);
  }
  rows.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);return {limit,codes,rows};
}
function reverseBinomials(limit) {
 const cap=(BigInt(limit)-11n)/10n, actual=new Set(),codes=new Set();
 const primeExp=e=>{for(let p=2;p*p<=e;p++)if(e%p===0)return false;return e>1;};
 function isPrime(n){if(n<2)return false;if(n%2===0)return n===2;for(let j=3;j*j<=n;j+=2)if(n%j===0)return false;return true;}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 const L=BigInt(limit);
 function inspect(c){
   if(c>cap||codes.has(c))return;codes.add(c);
   const raw=String(c),last=raw.length;
   if(last<2)return;
   function rec(stop,N,next,pp){
     if(!stop){if(N>10n*c+10n&&N<=100n*c+10n&&gcd(10n*c,N-10n)===1n&&pp.every(isPrime))actual.add(N+","+c);return;}
     for(let j=stop-1;j>=1&&stop-j<=2;j--){
       if(raw[j]==="0")continue;
       const e=Number(raw.slice(j,stop));
       if(e>50)continue;
       for(let i=j-1;i>=0;i--){
         if(i===1||raw[i]==="0")continue;
         const p=Number(raw.slice(i,j));if(p>=next)break;
         if(p<3||p%2===0||p%5===0)continue;
         let power=BigInt(p)**BigInt(e);
         if(N*power>L)break;
         rec(i,N*power,p,[p,...pp]);
       }
     }
   }rec(last,1n,Infinity,[]);
 }
 const powersTen=[];for(let t=1n;t<=cap;t*=10n)powersTen.push(t);
 for(const t of powersTen){
   inspect(t);
   for(let a=2n;a*a*a*t<=cap;a++)if(a%10n!==0n){
     let v=a*a*a,e=3;
     while(v*t<=cap){if(primeExp(e))inspect(t*v);e++;v*=a;}
   }
   for(let a=1n;;a++){
      const v=a**4n;
      if(4n*t*v>cap)break;
      for(const u of [4n*v,25n*v])if(u%10n!==0n)inspect(t*u);
   }
 }
 return {limit,code_count:codes.size,rows:[...actual].map(x=>x.split(",").map(Number)).sort((a,b)=>a[0]-b[0])};
}
function fingerprint(C,F){
  const factor=n=>{let fs=[];for(let d=2;d*d<=n;d+=d===2?1:2)if(n%d===0){let e=0;while(n%d===0){n/=d;e++;}fs.push([d,e]);}if(n>1)fs.push([n,1]);return fs;};
  const pw=(x,k,m)=>{let s=1n;for(const b of BigInt(k).toString(2)){s=s*s%m;if(b==="1")s=s*x%m;}return s;};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function tinyLog(x,y,o,m){const step=Math.ceil(Math.sqrt(o));if(step>1000000)return null;
    const cache=new Map;let s=1n;for(let j=0;j<step;j++){if(!cache.has(s))cache.set(s,j);s=s*x%m;}
    const giant=pw(x,((o-step%o)%o),m);let v=y;
    for(let k=0;k*step<o;k++,v=v*giant%m)if(cache.has(v)){const r=(k*step+cache.get(v))%o;if(pw(x,r,m)!==y)throw Error("log");return r;}
    throw Error("no local log");}
  const pps=factor(F-10),local=[];
  for(const [p,e]of pps){const m=p**e,Phi=m/p*(p-1),M=BigInt(m),y=M-pw(10n*BigInt(C),Phi-1,M);let o=Phi;
    for(const [q]of factor(Phi))while(o%q===0&&pw(10n,o/q,M)===1n)o/=q;
    const z=Number(pw(y,o,M));
    local.push({m,p,e,Phi,o,y:Number(y),z});}
  const failing=local.find(x=>x.z!==1);
  if(failing)return {F,C,mode:"power",...failing};
  for(let i=0;i<local.length;i++)for(let j=0;j<i;j++){const a=local[i],b=local[j],k=gcd(a.o,b.o);
    if(k===1)continue;
    const projection=x=>{const m=BigInt(x.m),g=pw(10n,x.o/k,m),v=pw(BigInt(x.y),x.o/k,m);
      return {g:Number(g),v:Number(v),log:tinyLog(g,v,k,m),m:x.m,o:x.o,y:x.y};};
    const a1=projection(a),b1=projection(b);if(a1.log===null||b1.log===null)return {F,C,mode:"large projection",k,local};
    if(a1.log!==b1.log)return {F,C,mode:"incompatible",k,a:a1,b:b1};}
  return {F,C,mode:"integral family",local};
}
function firstLog(item){
const z=n=>{const a=[];for(let p=2;p*p<=n;p+=(p===2?1:2))if(n%p===0){let e=0;while(n%p===0){n/=p;e++;}a.push([p,e]);}if(n>1)a.push([n,1]);return a;};
const pow=(x,e,m)=>{let y=1n;for(const b of BigInt(e).toString(2)){y=y*y%m;if(b==="1")y=y*x%m;}return y;};
const eg=(a,b)=>b?((s)=>[s[1],s[0]-(a/b)*s[1]])(eg(b,a%b)):[1n,0n];
const gcd=(a,b)=>b?gcd(b,a%b):a,norm=(a,m)=>(a%m+m)%m;
function combine(A,M,B,N){const g=gcd(M,N);if((B-A)%g)throw Error("CRT failure");let V=N/g;
 const s=norm((B-A)/g*eg(M/g,V)[0],V),P=M*V;return[norm(A+M*s,P),P];}
function dlog(g,y,o,m){const t=Math.ceil(Math.sqrt(o)),tab=new Map();let v=1n;for(let j=0;j<t;j++,v=v*g%m)tab.set(v,j);const b=pow(g,(o-(t%o))%o,m);v=y;for(let h=0;h*t<o;h++,v=v*b%m)if(tab.has(v)){const r=(h*t+tab.get(v))%o;if(pow(g,r,m)!==y)throw Error("false dlog");return r;}throw Error("missing dlog");}
let ans=[0n,1n],sources=[];
for(const v of item.local){const m=BigInt(v.m),y=BigInt(v.y);let sol=[0n,1n],f=[];
 for(const [p,e]of z(v.o)){const a=p**e,g=pow(10n,v.o/a,m),h=pow(y,v.o/a,m),l=dlog(g,h,a,m);sol=combine(...sol,BigInt(l),BigInt(a));f.push([p,e,l]);}
 if(pow(10n,sol[0],m)!==y||sol[1]!==BigInt(v.o))throw Error("bad PH join");
 sources.push({...v,factors:f,log:Number(sol[0])});ans=combine(...ans,...sol);}
const [zero,period]=ans,first=zero||period,D=BigInt(item.F-10),C=BigInt(item.C);
if((10n*C*pow(10n,first,D)+1n)%D!==0n||pow(10n,period,D)!==1n)throw Error("whole quotient not integral");
return {F:item.F,C:item.C,cofactor_factors:z(item.F),code_factors:z(item.C),first:String(first),period:String(period),sources};}
const expected=JSON.parse(readFileSync(new URL("./quadrillion-receipt.json",import.meta.url),"utf8"));
const z=parseCyclotomicCodes(expected.max_cofactor), w=reverseBinomials(expected.max_cofactor);
if(z.codes!==expected.all_exceptional_codes||z.codes!==w.code_count||JSON.stringify(z.rows)!==JSON.stringify(w.rows)||JSON.stringify(z.rows)!==JSON.stringify(expected.parsed_pairs))throw Error("original parse lists differ");
const v=z.rows.map(([F,C])=>fingerprint(C,F));
const successes=v.filter(x=>x.mode==="integral family").map(firstLog);
if(JSON.stringify(v)!==JSON.stringify(expected.verdicts)||JSON.stringify(successes)!==JSON.stringify(expected.integral))throw Error("indexed local or global congruences differ");
for(const r of successes){let n=BigInt(r.F),c="";for(const [p,e]of r.cofactor_factors){n/=BigInt(p)**BigInt(e);c+=String(p)+String(e);}if(n!==1n||BigInt(c)!==BigInt(r.C))throw Error("wrong original cofactor code");}
if(BigInt(successes[0].first)%3n!==2n||BigInt(successes[0].period)%3n!==2n||BigInt(successes[1].first)%3n!==2n||BigInt(successes[1].period)%3n!==0n)throw Error("wrong algebraic progressions");
console.log(JSON.stringify({codes:z.codes,pairs:z.rows.length,integral:successes.length,fully_composite:expected.full_composite}));
