const {gcdNumber,gcdBig,rootFloor,positiveDivisors}=require("./slope.cjs");
function stripList(H){
 const groups=new Map();
 for(let a=1;a<=H;a++)for(let b=a+1;b<=H;b++){const d=b**3-a**3;let v=groups.get(d);if(!v){v=[];groups.set(d,v);}v.push([a,b]);}
 const strips=new Set();
 for(const v of groups.values())for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)for(let k=j+1;k<v.length;k++){
  const s=[...v[i],...v[j],...v[k]];if(new Set(s).size!==6)continue;
  const g=s.reduce(gcdNumber);strips.add(s.map(n=>n/g).join("\t"));
 }
 return [...strips].map(s=>s.split("\t").map(Number)).sort((a,b)=>(a[4]**3-a[0]**3)-(b[4]**3-b[0]**3));}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function qSearch(strip,lower,upper){
 const D=BigInt(strip[2]**3-strip[0]**3),E=BigInt(strip[4]**3-strip[0]**3);
 const primes=primeList(Math.max(31,Math.ceil(Math.sqrt(upper)),Math.floor(upper/1729)));
 const split=primes.filter(p=>p%3===1), ds=positiveDivisors(Number(D)).map(BigInt);
 const out={lower,upper,denominators:0,differences:0,pairs:[],columns:[]};
 const mods=[64,63,65,73,79,97,103],sq=mods.map(m=>new Set(Array.from({length:m},(_,i)=>i*i%m)));
 function check(q){
  out.denominators++;const Q=BigInt(q),C=Q**3n,d=D*C;
  let rem=q,d0=D,common=1n;const opt=[];
  for(let j=0;rem>1;j++){
   const p=primes[j]**2<=rem?primes[j]:rem;if(rem%p)continue;
   const P=BigInt(p);let e=1n;
   do{rem/=p;e*=P**3n;}while(rem%p===0);
   while(d0%P===0n){d0/=P;e*=P;}
   if(p%3===1)opt.push(e);else common*=p===3?e/3n:e;
  }
  const residual=ds.filter(v=>d0%v===0n);
  for(let mask=1;mask<2**opt.length;mask++){
   let h0=common,used=0;for(let i=0;i<opt.length;i++)if(mask&(1<<i)){h0*=opt[i];used++;}
   if(opt.length-used<3||h0**3n>=d)continue;
   for(const v of residual){const h=h0*v;if(h**3n>=d)continue;out.differences++;
    const t=4n*(d/h)-h*h;if(t%3n)continue;const t3=t/3n;
    if(mods.some((m,i)=>!sq[i].has(Number(t3%BigInt(m)))))continue;
    const r=rootFloor(t3,2);if(r*r!==t3||r<=h||(r-h)%2n)continue;
    const x=(r-h)/2n,y=x+h,n=x**3n+E*C,z=rootFloor(n,3);
    if(y**3n-x**3n!==d)throw Error("pair mismatch");
    out.pairs.push([q,String(x),String(y),String(n),String(z)]);
    if(z**3n===n&&gcdBig(gcdBig(gcdBig(x,y),z),Q)===1n)out.columns.push([q,String(x),String(y),String(z)]);
   }
  }
 }
 // Give each q to its four smallest distinct split prime factors.
 for(let i=0;i+3<split.length&&split[i]**4<=upper;i++)for(let j=i+1;j+2<split.length;j++){
  const ij=split[i]*split[j];if(ij*split[j]**2>upper)break;
  for(let k=j+1;k+1<split.length;k++){
   const ijk=ij*split[k];if(ijk*split[k]>upper)break;
   for(let l=k+1;l<split.length;l++){
    const base=ijk*split[l];if(base>upper)break;
    for(let t=Math.floor(lower/base)+1;t<=Math.floor(upper/base);t++){
     let u=t;
     for(const p of [split[i],split[j],split[k],split[l]])while(u%p===0)u/=p;
     let extra=false;
     for(let m=0;!extra&&split[m]<split[l]&&split[m]<=u;m++)if(u%split[m]===0)extra=true;
     if(!extra)check(t*base);
    }
   }
  }
 }
 return out;
}
if (require.main===module){
  const list=stripList(500);
  const output=process.argv[2]==="extension"?qSearch(list[0],100000000,1000000000):list.map((strip,i)=>({strip,...qSearch(strip,0,i?10000000:100000000)}));
  console.log(JSON.stringify(output,null,2));
}
module.exports={stripList,qSearch};
