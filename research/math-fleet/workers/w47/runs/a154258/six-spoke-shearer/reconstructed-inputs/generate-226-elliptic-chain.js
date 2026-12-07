"use strict";
function modpow2(a,n,p){let z=1n;while(n){if(n%2n)z=z*a%p;a=a*a%p;n/=2n}return z}
function probable(n){if(n<2n)return false;for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===a)return true;if(n%a===0n)return false;let d=n-1n,s=0;while(d%2n===0n){d/=2n;s++}let z=modpow2(a,d,n);if(z===1n||z===n-1n)continue;let yes=false;for(let i=1;i<s;i++){z=z*z%n;if(z===n-1n){yes=true;break}}if(!yes)return false}return true}function rootFloor(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function rootMod(a,p){
  a=(a%p+p)%p;if(a===0n)return 0n;
  if(modpow2(a,(p-1n)/2n,p)!==1n)return null;
  if(p%4n===3n)return modpow2(a,(p+1n)/4n,p);
  let s=0,d=p-1n;while(d%2n===0n){d/=2n;s++}
  let non=2n;while(modpow2(non,(p-1n)/2n,p)!==p-1n)non++;
  let c=modpow2(non,d,p),x=modpow2(a,(d+1n)/2n,p),t=modpow2(a,d,p),m=s;
  while(t!==1n){let i=1,v=t*t%p;while(v!==1n){v=v*v%p;if(++i>=m)throw Error("Invalid Tonelli root")}
    const b=modpow2(c,1n<<BigInt(m-i-1),p);x=x*b%p;c=b*b%p;t=t*c%p;m=i;
  }if(x*x%p!==a)throw Error("Invalid sqrt");return x;
}
function cmRepresent(n,d,sqrt=rootMod){
  const reps=new Map();
  function tryRoot(N,D,r,scale){
    let a=N,b=r;while(b*b>N){const c=a%b;a=b;b=c}
    if(b===0n)return;const rem=N-b*b;if(rem%D!==0n)return;
    const v=rootFloor(rem/D);if(D*v*v!==rem)return;
    const x=b*scale,y=v*scale;if(x*x+d*y*y===4n*n)reps.set(x+","+y,[x,y]);
  }
  const r=sqrt(-d,n);if(r===null)return [];
  for(const t of [r,n-r]){
    tryRoot(n,d,t,2n);
    for(let i=0n;i<4n;i++){const s=t+i*n;if((s*s+d)%4n===0n)tryRoot(4n*n,d,s,1n)}
  }
  if(d%4n===0n){
    const f=d/4n,v=sqrt(-f,n);if(v!==null)for(const t of [v,n-v]){
      let a=n,b=t;while(b*b>n){const c=a%b;a=b;b=c}
      if(b===0n)continue;
      const rem=n-b*b;if(rem%f)continue;const y=rootFloor(rem/f);
      if(4n*b*b+d*y*y===4n*n)reps.set(2n*b+","+y,[2n*b,y]);
    }
  }
  return Array.from(reps.values());
}
function primeList(B){const bad=new Uint8Array(B+1),l=[];for(let i=2;i<=B;i++)if(!bad[i]){l.push(i);if(i*i<=B)for(let j=i*i;j<=B;j+=i)bad[j]=1}return l}
function traceOrders(n,ds,primes){
  const rows=[],seen=new Set();
  for(const b of ds){const d=BigInt(b);
    for(const [t,v] of cmRepresent(n,d)){
      let traces=[t];if(b===3)traces.push((t+3n*v)/2n,(t-3n*v)/2n);if(b===4)traces.push(2n*v);
      for(const x of traces)for(const sign of [1n,-1n]){
        const m=n+1n+sign*x,key=String(m);if(seen.has(key))continue;seen.add(key);
        let q=m;const fac=[];
        for(const h of primes){const z=BigInt(h);if(q%z===0n){let e=0;while(q%z===0n){q/=z;e++}fac.push([h,e])}}
        if(q>=n||q<=((rootFloor(rootFloor(n))+2n)**2n))continue;
        rows.push({D:b,t:String(t),v:String(v),m:key,factors:fac,q:String(q),prp:probable(q)});
      }
    }
  }return rows;
}function classForms(d){const forms=[];
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){
    const n=b*b+d;if(n%(4*a))continue;const c=n/(4*a);
    if(a>c||((a===Math.abs(b)||a===c)&&b<0)||gcd(gcd(a,b),c)!==1)continue;
    forms.push([a,b,c]);
  }return forms;
}
function discriminants(B,K){const z=[];for(let d=3;d<=B;d++)if([0,3].includes(d%4)){
  const forms=classForms(d);
  if(forms.length&&forms.length<=K)z.push([d,forms.length]);
}z.sort((x,y)=>x[1]-y[1]||x[0]-y[0]);return z.map(x=>x[0]);}function hilbertPoly(d) {
  const forms=classForms(d),digits=Math.ceil(145+Math.PI*Math.sqrt(d)*(2+forms.reduce((s,f)=>s+1/f[0],0))/Math.log(2));
  const S=1n<<BigInt(digits),C=(a,b=0n)=>[a,b];
  const add=(a,b)=>C(a[0]+b[0],a[1]+b[1]),sub=(a,b)=>C(a[0]-b[0],a[1]-b[1]);
  const mul=(a,b)=>C((a[0]*b[0]-a[1]*b[1])/S,(a[0]*b[1]+a[1]*b[0])/S);
  const by=(a,b)=>C(a[0]*b,a[1]*b),abs=a=>a<0n?-a:a;
  function div(a,b){const e=b[0]**2n+b[1]**2n;if(!e)throw Error("Complex division by zero");return C(S*(a[0]*b[0]+a[1]*b[1])/e,S*(a[1]*b[0]-a[0]*b[1])/e)}
  function atan(v){let z=S/v,s=0n;for(let i=1n;z!==0n;i+=2n){s+=z/i;z=-z/(v*v)}return s}
  const pi=16n*atan(5n)-4n*atan(239n);
  function exp(x){let a=x,k=0;while(abs(a)>S/16n){a/=2n;k++}
    let term=S,s=S;for(let i=1n;term!==0n;i++){term=term*a/(S*i);s+=term}for(let i=0;i<k;i++)s=s*s/S;return s;}
  function cis(x){let a=S,b=x,cs=a,sn=b;for(let i=1n;a||b;i++){
    a=-a*x*x/(S*S*2n*i*(2n*i-1n));b=-b*x*x/(S*S*2n*i*(2n*i+1n));cs+=a;sn+=b;
  }return C(cs,sn)}
  const limit=Math.ceil(digits/7)+15, s3=Array(limit).fill(0n),s5=Array(limit).fill(0n);
  for(let i=1;i<limit;i++){const v=BigInt(i);for(let j=i;j<limit;j+=i){s3[j]+=v**3n;s5[j]+=v**5n}}
  const sd=rootFloor(BigInt(d)*S*S);
  function jval(a,b) {
    const rad=exp(-pi*sd/(S*BigInt(a))),unit=cis(-pi*BigInt(b)/BigInt(a)),q=C(rad*unit[0]/S,rad*unit[1]/S);
    let E4=C(S),E6=C(S),power=C(S);
    for(let i=1;i<limit;i++){
      power=mul(power,q);if(!power[0]&&!power[1])break;
      E4=add(E4,by(power,240n*s3[i]));E6=sub(E6,by(power,504n*s5[i]));
    }
    const a3=mul(E4,mul(E4,E4));
    return div(by(a3,1728n),sub(a3,mul(E6,E6)));
  }
  let poly=[C(S)];
  for(const [a,b] of forms){const j=jval(a,b),p=Array.from({length:poly.length+1},()=>C(0n));
    poly.forEach((v,i)=>{p[i]=sub(p[i],mul(v,j));p[i+1]=add(p[i+1],v)});poly=p;
  }
  return poly.map(([r,i])=>{const k=r>=0n?(r+S/2n)/S:(r-S/2n)/S;
    if(abs(i)>S/16n||abs(r-k*S)>S/16n)throw Error("Insufficient class polynomial precision d="+d);return k;
  });
}function pos(a,n){a%=n;return a<0n?a+n:a}
function inverse(a,n){let x=pos(a,n),y=n,u=1n,v=0n;while(y){const k=x/y;[x,y]=[y,x-k*y];[u,v]=[v,u-k*v]}if(x!==1n)throw Error("Nonunit denominator "+x);return pos(u,n)}
function oneClassRoot(H,n) {
  const normal=a=>{while(a.length&&a[a.length-1]===0n)a.pop();return a};
  function remainder(u,v){const a=u.slice(),inv=inverse(v.at(-1),n);
    for(let i=a.length-v.length;i>=0;i--){const c=a[i+v.length-1]*inv%n;if(c)for(let j=0;j<v.length;j++)a[i+j]=pos(a[i+j]-c*v[j],n)}
    return normal(a);
  }
  function gcd(a,b){while(b.length){const t=remainder(a,b);a=b;b=t}const v=inverse(a.at(-1),n);return a.map(x=>x*v%n)}
  function multiply(a,b,m){if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return remainder(c.map(x=>x%n),m)}
  function power(a,e,m){let r=[1n];while(e){if(e%2n)r=multiply(r,a,m);a=multiply(a,a,m);e/=2n}return r}
  let h=normal(H.map(x=>pos(x,n)));if(h.length<2)throw Error("Constant class polynomial");
  if(h.length>2){let a=power([0n,1n],n,h);while(a.length<2)a.push(0n);a[1]=pos(a[1]-1n,n);h=gcd(h,normal(a));}
  if(h.length<2) return null;
  while(h.length>2){let split=false;
    for(let t=0;t<256;t++){let u=power([BigInt(t),1n],(n-1n)/2n,h);if(!u.length)u=[0n];u[0]=pos(u[0]-1n,n);
      const v=gcd(h,normal(u));if(v.length>1&&v.length<h.length){h=v;split=true;break}
    }if(!split)throw Error("Unable to separate class roots");
  }
  return pos(-h[0]*inverse(h[1],n),n);
}
function scalarJacobian(k,P,A,n) {
  const red=a=>pos(a,n);
  function twice(T){
    if(!T||!T[1])return null;
    const [x,y,z]=T,yy=y*y%n,zz=z*z%n,m=red(3n*x*x+A*zz*zz),s=4n*x*yy%n;
    const x2=red(m*m-2n*s);return [x2,red(m*(s-x2)-8n*yy*yy),2n*y*z%n];
  }
  function plus(T){
    if(!T)return [P[0],P[1],1n];const [x,y,z]=T,zz=z*z%n,u=P[0]*zz%n,s=P[1]*z%n*zz%n;
    const h=red(u-x),r=red(s-y);if(!h)return !r?twice(T):null;
    const hh=h*h%n,hhh=hh*h%n,v=x*hh%n,x2=red(r*r-hhh-2n*v);
    return [x2,red(r*(v-x2)-y*hhh),z*h%n];
  }
  let T=null;for(const b of k.toString(2)){T=twice(T);if(b==="1")T=plus(T)}return T;
}
function ellipticLink(step,poly) {
  const n=BigInt(step.N),m=BigInt(step.m),q=BigInt(step.q);
  if(m%q)throw Error("Bad group order factor");
  const j=oneClassRoot(poly,n);if(j===null)return null;
  let g=2n;while(modpow2(g,(n-1n)/2n,n)===1n||(n%3n===1n&&modpow2(g,(n-1n)/3n,n)===1n))g++;
  const curves=[];
  if(j===0n){for(let i=0;i<6;i++)curves.push([0n,modpow2(g,BigInt(i),n)])}
  else if(j===1728n%n){for(let i=0;i<4;i++)curves.push([modpow2(g,BigInt(i),n),0n])}
  else{const a=j*inverse(1728n-j,n)%n;for(const t of [1n,g])curves.push([3n*a*t*t%n,2n*a*t*t*t%n])}
  for(const [A,B] of curves)for(let x=1n,tries=0;x<96n&&tries<7;x++){
    let y=rootMod((x*x%n*x+A*x+B)%n,n);if(y===null||y===0n)continue;tries++;
    const T=scalarJacobian(m/q,[x,y],A,n);if(!T)continue;const iz=inverse(T[2],n),zz=iz*iz%n,Q=[T[0]*zz%n,T[1]*zz%n*iz%n];
    if(scalarJacobian(q,Q,A,n)===null)return {n:String(n),q:String(q),a:String(A),b:String(B),x:String(Q[0]),y:String(Q[1]),D:step.D};
  }
  return null;
}
module.exports={modpow2,probable,rootFloor,rootMod,cmRepresent,primeList,discriminants,hilbertPoly,ellipticLink};
if(require.main===module){
const fs=require("node:fs"),path=require("node:path");
const source=JSON.parse(fs.readFileSync(path.join(__dirname,"226-digit-orders.json"),"utf8"));
const links=source.map(z=>{
  const h=hilbertPoly(z.D),link=ellipticLink(z,h);if(!link)throw Error("No point found for "+z.N);return link;
});
console.log(JSON.stringify({leaf:source.at(-1).q,links},null,2));
}
