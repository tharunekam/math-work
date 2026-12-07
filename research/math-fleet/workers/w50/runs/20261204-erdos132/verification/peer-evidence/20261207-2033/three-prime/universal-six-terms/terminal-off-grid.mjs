export function escape(){
 const P=510510,mod=(v,m)=>(v%m+m)%m,gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 function factors(n){const f=[];for(let d=2;d*d<=n;d++)if(n%d===0){f.push(d);while(n%d===0)n/=d;}if(n>1)f.push(n);return f;}
 const orders=new Set();for(let d=1;d<=4;d++){const v=d*P;for(let i=1;i*i<=v;i++)if(v%i===0){orders.add(i);orders.add(v/i);}}
 const Nlist=[...orders].filter(n=>30%n!==0&&factors(n).reduce((z,p)=>z/p*(p-1),n)<=992).sort((a,b)=>a-b);
 const cases=[[-2,-2,2],[-2,2,2]].map((K,idx)=>{
  const rays=[0,2,4],S=[[],...rays.map(r=>[r]),...rays.map((r,i)=>[r,mod(r+K[i]+15,30)])];
  return {K,S,W:[5,idx?3:1],refs:[4,2,1,1,0,0,0],pins:Array.from({length:7},(_,i)=>({i,tested:0,passes:[]}))};
 });
 function split(L,serial){
  function prime(n){if(n===151)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;}
  let ell=1,seen=0;while(seen<=serial){ell+=L;if(prime(ell))seen++;}if(ell*ell>Number.MAX_SAFE_INTEGER)throw Error('unsafe residue product');
  const pow=(a,n)=>{let r=1;while(n){if(n%2)r=r*a%ell;a=a*a%ell;n=Math.floor(n/2);}return r;};
  const primes=factors(L);let z;for(let g=2;g<ell;g++){let y=pow(g,(ell-1)/L);if(primes.every(p=>pow(y,L/p)!==1)){z=y;break;}}
  if(!z)throw Error('primitive root missing');let W=[1];for(let i=1;i<L;i++)W.push(W.at(-1)*z%ell);return {ell,pow,W};
 }
 for(const N of Nlist){const L=lcm(30,N),step=L/N,unit=L/30;
 const spl=[split(L,0),split(L,1)];
 for(const row of cases){
  const pre=spl.map(({ell,W,pow})=>{const val=(sum,k)=>mod(sum.reduce((s,e)=>s+W[mod(e*unit*k,L)],0),ell);
   const X=row.S.map(v=>val(v,1)),bar=row.S.map(v=>val(v,-1)),[u,v]=row.W;
   return {X,bar,rho:[mod(X[u]-X[v],ell),mod(bar[u]-bar[v],ell)],ell,pow,W};});
  for(const pin of row.pins){const i=pin.i,K=row.K;
   const old=i===0?[0,2,4]:i<=3?[mod([0,2,4][i-1]+15,30),mod([0,2,4][i-1]+K[i-1]+15,30)]:[mod([0,2,4][i-4]+K[i-4],30)];
   for(let j=1;j<N;j++){
    if(gcd(j,N)!==1)continue;const e=j*step;
    if(old.some(h=>6*Math.min(mod(e-h*unit,L),mod(h*unit-e,L))>=L))continue;
    pin.tested++;let valid=true;
    for(const {X,bar,rho,ell,pow,W}of pre){
     const refs=[row.refs[i],...row.S.map((_,k)=>k).filter(k=>k!==i&&k!==row.refs[i])];
     for(const k of refs){const t=mod(X[k]-X[i],ell),ct=mod(bar[k]-bar[i],ell);
      let fits=false;for(const [rn,rd]of [[1,1],rho]){
       function fg(h){const z=W[mod(h*e,L)],F=z*mod(z-t,ell)%ell,G=mod(1-ct*z,ell);return [F*rd%ell,G*rn%ell];}
       const [f,g]=fg(1);if(pow(f,L)!==pow(g,L))continue;
       let ok=true;for(const h of [31,61,151]){const [fh,gh]=fg(h);if(fh*pow(g,h)%ell!==gh*pow(f,h)%ell){ok=false;break;}}
       if(ok){fits=true;break;}
      }if(!fits){valid=false;break;}
     }if(!valid)break;
    }
    if(valid)pin.passes.push([j,N]);
   }
  }
 }}
 return {Nlist,cases:cases.map(({K,W,refs,pins})=>({K,W,refs,pins})),tested:cases.flatMap(c=>c.pins).reduce((s,p)=>s+p.tested,0)};
}