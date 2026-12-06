function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;
function coefficientCertificate(){
  const D=345,M=720720,unit=[6761,364];
  function mul(a,b,p){return [(a[0]*b[0]+(D*a[1]%p)*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p];}
  function pw(n,p){let a=unit.map(z=>z%p),u=[1,0];for(;n;n=Math.floor(n/2)){if(n%2)u=mul(u,a,p);a=mul(a,a,p);}return u;}
  function order(p){let n=p-(power(D%p,(p-1)/2,p)===1?1:-1);for(const [q]of factors(n))while(n%q===0&&pw(n/q,p).join()==="1,0")n/=q;return n;}
  function accept(H,p,iv,sq){const c=mod(H-83,p)*iv%p;for(const [s,x]of [[7,3363],[7,3],[161,80]]){const f=(s*(1+(x%p)*c))%p;if(sq?!sq[f]:f&&power(f,(p-1)/2,p)!==1)return false;}return true;}
  const seeds=[];for(let v=-250;v<=250;v++){if(2*D*v*v>77**2*(unit[0]-1))continue;const n=77**2+D*v*v,h=Math.floor(Math.sqrt(n));if(h*h===n)seeds.push([h,v]);}
  const ps=primes(500000),qs=primes(650).filter(q=>M%q!==0),qset=new Set(qs),tabs=[],groups=new Map;
  for(const p of ps){if(480*345*161*7%p===0)continue;const o=order(p);if(p<=100000&&M%o===0)tabs.push([p,o]);const q=o/gcd(o,M);if(qset.has(q)){if(!groups.has(q))groups.set(q,[]);groups.get(q).push([p,o]);}}
  tabs.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
  const rows=[],lifts=[];
  for(const seed of seeds){const live=new Uint8Array(M).fill(1);const active=[];let left=M;
    for(const [p,o]of tabs){const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;const iv=eg(480%p,p),set=new Uint8Array(o);let z=seed.map(u=>mod(u,p)),step=unit.map(a=>a%p);
      for(let j=0;j<o;j++){set[j]=Number(accept(z[0],p,iv,sq));z=mul(z,step,p);}
      const prev=left;for(let j=0;j<M;j++)if(live[j]&&!set[j%o]){left--;live[j]=0;}if(left<prev)active.push([p,o,left]);if(!left)break;
    }
    const indices=[];for(let i=0;i<M;i++)if(live[i])indices.push(i>M/2?i-M:i);rows.push({seed,active,indices});
    for(const n of indices){let period=BigInt(M),used=[];for(const q of qs){let a=Array.from({length:q},(_,j)=>j);const cert=[];
        for(const [p,o]of groups.get(q)||[]){const iv=eg(480%p,p),base=mul(seed.map(t=>mod(t,p)),pw(mod(n,o),p),p);let pass=[];
          for(const j of a){const H=mul(base,pw((M%o)*j%o,p),p)[0];if(accept(H,p,iv,null))pass.push(j);}
          if(pass.length<a.length)cert.push([p,o,pass.length]);a=pass;if(a.length===1&&a[0]===0)break;
        }
        if(a.length!==1||a[0]!==0)continue;used.push([q,cert]);period*=BigInt(q);if(String(period).length>=163)break;
      }
      if(period<10n**140n)throw Error("insufficient index coverage");lifts.push({seed,n,period:String(period),used});
    }
  }
  return {M,rows,lifts};
}
function verifyCoefficientCertificate(c){
 const M=c.M,prime=p=>p>=2&&factors(p).length===1&&factors(p)[0][1]===1;
 function multiply(a,b,p){return [mod(a[0]*b[0]+345n*a[1]*b[1],p),mod(a[0]*b[1]+a[1]*b[0],p)];}
 function epow(n,p){let a=[6761n,n<0n?-364n:364n],u=n<0n?-n:n,z=[1n,0n];for(;u;u>>=1n){if(u&1n)z=multiply(z,a,p);a=multiply(a,a,p);}return z;}
 function tab(p,o,seed,start,step,length){const P=BigInt(p);if(!prime(p)||480*345*161*7%p===0||epow(BigInt(o),P).join()!=="1,0")throw Error("invalid prime or period");
   const h=multiply(seed.map(BigInt),epow(BigInt(start),P),P),t=epow(BigInt(step),P);let u=Number(h[0]),v=Number(multiply(h,t,P)[0]);let table=new Uint8Array(length),sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;
   for(let j=0;j<length;j++){table[j]=Number([[7,3],[161,80],[7,3363]].every(([s,x])=>sq[(s*480%p)*mod(480+x*(u-83),p)%p]));[u,v]=[v,mod(2*Number(t[0])*v-u,p)];}return table;}
 const K=new Map;let seeds=[];for(let v=0;2*345*v*v<=77**2*6760;v++){const H=sqrt(77n**2n+345n*BigInt(v*v));if(H*H===77n**2n+345n*BigInt(v*v)){seeds.push([Number(H),v]);if(v)seeds.push([Number(H),-v]);}}
 if(seeds.map(r=>r.join()).sort().join("|")!==c.rows.map(r=>r.seed.join()).sort().join("|"))throw Error("norm seeds");
 let baseChecks=0,liftChecks=0;
 for(const {seed,indices,active}of c.rows){let a=Array.from({length:M},(_,j)=>j);for(const[p,o,h]of active){if(M%o)throw Error("base period");const t=tab(p,o,seed,0,1,o);a=a.filter(j=>t[j%o]);if(a.length!==h)throw Error("base sieve");baseChecks++;}
    if(a.map(j=>j>M/2?j-M:j).join()!==indices.join())throw Error("base classes");for(const i of indices)K.set(seed.join()+"/"+i,false);}
 const answers=new Set;
 for(const {seed,n,period,used}of c.lifts){const key=seed.join()+"/"+n;if(!K.has(key)||K.get(key))throw Error("duplicate");K.set(key,true);let L=BigInt(M);
   for(const [q,steps]of used){if(!prime(q)||L%BigInt(q)===0n)throw Error("lift prime");let a=Array.from({length:q},(_,j)=>j);
     for(const [p,o,h]of steps){if(M*q%o)throw Error("lift period");const t=tab(p,o,seed,n,M,q);a=a.filter(j=>t[j]);if(a.length!==h)throw Error("lift sieve");liftChecks++;}
     if(a.join()!=="0")throw Error("noncentral lift");L*=BigInt(q);}
   if(String(L)!==period||L<=10n**140n)throw Error("height");
   let [u,v]=seed.map(BigInt);for(let j=0;j<Math.abs(n);j++){const w=BigInt(Math.sign(n))*364n;[u,v]=[6761n*u+345n*w*v,w*u+6761n*v];}
   if((u-83n)%480n)throw Error("lifted coefficient");const C=(u-83n)/480n;
   for(const [x,s]of [[3n,7n],[80n,161n],[3363n,7n]]){const X=1n+x*C;if(X%s||sqrt(X/s)**2n!==X/s)throw Error("square test");}answers.add(String(C));}
 if([...K.values()].some(v=>!v)||[...answers].sort().join()!=="2,542089")throw Error("answers");
 return {seeds:seeds.length,baseChecks,liftChecks,coefficients:[...answers].sort()};
}

import fs from "node:fs";
const receipt=JSON.parse(fs.readFileSync(new URL("./coefficient-three-receipt.json",import.meta.url),"utf8"));
if(process.argv[2]==="rebuild" && JSON.stringify(coefficientCertificate())!==JSON.stringify(receipt))throw Error("rebuild mismatch");
console.log(JSON.stringify(verifyCoefficientCertificate(receipt)));