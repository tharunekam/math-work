function codedExperiment(){
 const check=(b,s)=>{if(!b)throw Error(s)},mod=(a,p)=>(a%p+p)%p,add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],N=([x,y])=>x*x+y*y;
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 function inv(a,m){let r=m,s=mod(a,m),u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}check(r===1n,"inverse");return mod(u,m)}
 function prime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true}
 function root(p){for(let x=1n;x<p;x++)if(mod(x*x+1n,p)===0n)return x;throw Error("root")}
 function liftRoot(p,i,e){let m=p;for(let j=1;j<e;j++){i+=m*mod(-((i*i+1n)/m)*inv(2n*i,p),p);m*=p}check((i*i+1n)%m===0n,"lift root");return i}
 function CRT(rs,ms){let x=0n,M=1n;for(let j=0;j<ms.length;j++){let m=ms[j];x+=M*mod((rs[j]-x)*inv(M,m),m);M*=m}x=x>M/2n?x-M:x;return x%2n?x+M:x}
 function vp(n,p){check(n!==0n,"vp zero");let v=0;while(n%p===0n){n/=p;v++}return [v,n]}
 const blocks=[101n,1009n,10009n,100009n].map(start=>{let a=[];for(let p=start+(1n-start%4n+4n)%4n;a.length<2;p+=4n)if(prime(p))a.push(p);return a});
 function run(b){
  const t=2**b,ps=blocks.slice(0,b).flat(),io=ps.map(p=>liftRoot(p,root(p),6)),ms=ps.map(p=>p**3n),Q=ps.reduce((x,y)=>x*y,1n);
  const T=Array.from({length:b},(_,l)=>CRT(ps.map((p,j)=>Math.floor(j/2)===l?mod((p*p-1n)*inv(io[j],ms[j]),ms[j]):p*BigInt(2**l)),ms));
  const H=Array.from({length:t},(_,h)=>T.reduce((z,u,j)=>mul(z,[1n,h>>j&1?-u:u]),[1n,0n]));
  const A=[],types=[];let pointValChecks=0;
  for(let h=0;h<t;h++){A.push(mul(H[h],H[0]));types.push({h,k:0});for(let k=1;k<t;k++){A.push(mul(H[h],sub(H[k],H[0])));types.push({h,k})}}
  const keys=new Set(A.map(x=>x.join(",")));check(keys.size===A.length&&A.every(([x,y])=>!keys.has([-x,-y].join(","))),"disjoint");
  const L=N(mul(H[0],H[0])),valsL=ps.map(p=>vp(L,p));let pinChecks=0,decodes=0;
  for(let i=0;i<A.length;i++){const {h,k}=types[i];for(let j=0;j<ps.length;j++){const p=ps[j],bit=1<<Math.floor(j/2),z=mod(A[i][0]+io[j]*A[i][1],p**6n);const expect=k===0?4-2*Number(!!(h&bit)):k&bit?2-2*Number(!!(h&bit)):5-2*Number(!!(h&bit));check(z!==0n&&vp(z,p)[0]===expect,"point valuation");pointValChecks++}
   const d=N(add(A[0],A[i]));let recH=0,recK=0,decode=null;
   for(let j=0;j<ps.length;j++){const p=ps[j],bit=1<<Math.floor(j/2),[v,u]=vp(d,p),[lv,lu]=valsL[j],v0=v-lv;
    if(k===0){check(v0===((h&bit)?-2:0),"pin-pin valuation")}
    else if(h===0){check(d===L&&v0===0,"common")}
    else{const n=Number(!!(h&bit))+Number(!!(k&bit));check(n===2?v0===-4:n===1?v0===-1:v0>=0,"pin-target valuation");
     if(n===2){recH|=bit;recK|=bit}
     if(n===1){recH|=bit;const missing=Number(mod(u*inv(lu,p)*inv(2n,p)*inv(-2n*io[j],p),p));check(missing===(h&bit?k:h),"decode");decode={bit,missing};decodes++}
    }pinChecks++;
   }
   if(k&&h){if(decode){const x=decode.missing,y=(recH+recK)-x;check((x===h&&y===k)||(x===k&&y===h),"unordered recovery")}else check(h===k&&recH===h&&recK===k,"equal recovery")}
  }
  const cats=[new Set(),new Set(),new Set()],D=new Set();let G=0n,X=0n,edges=0,unitPairs=0,pin0=new Set(),pairPrimeChecks=0;
  for(let i=0;i<A.length;i++){if(N(A[i])>X)X=N(A[i]);for(let j=0;j<A.length;j++){const d=N(add(A[i],A[j]));check(d>0n,"positive");D.add(d);cats[Number(types[i].k!==0)+Number(types[j].k!==0)].add(d);G=gcd(G,d);if(d===L)edges++;if(i===0)pin0.add(d);let unit=true;for(let q=0;q<ps.length;q++){const p=ps[q],bit=1<<Math.floor(q/2),loc=a=>a.k===0?(a.h&bit?0:1):a.k&bit?(a.h&bit?-1:1):0;check((d%p!==0n)===(loc(types[i])*loc(types[j])===-1),"edge divisibility");if(d%p===0n)unit=false;pairPrimeChecks++}if(unit)unitPairs++}}
  check(G===1n&&pin0.size===t+1+t*(t-1)/2&&unitPairs===t+2,"summary");
  return {b,ps,io,T,Q,L,stats:{n:A.length,K:D.size,cats:cats.map(x=>x.size),G,X,edges,unitPairs,pin0:pin0.size,pointValChecks,pinChecks,decodes,pairPrimeChecks}};
 }
 return [1,2,3].map(run);
}
console.log(JSON.stringify(codedExperiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
