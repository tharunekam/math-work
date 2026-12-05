// Exact per-residue-cell cut search on the already excluded 1499 core.
function exactCuts(core) {
 const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r}return a};
 const vs=new Map();for(const p of core){let v=[],a=0,b=1;do{v.push(a);let c=(a+b)%p;a=b;b=c}while(a!==0||b!==1);vs.set(p,v)}
 const powers=(T)=>{let q=2,r=[];for(;q*q<=T;q++){if(T%q)continue;let x=1;while(T%q===0){T/=q;x*=q;r.push(x)}}if(T>1)r.push(T);return r};
 const cache=new Map();
 function maxima(p,g){
  let k=p+":"+g;if(cache.has(k))return cache.get(k);
  let v=vs.get(p),T=v.length,h=gcd(g,6),m=Array(h*h).fill(0),d=T/g;
  if(d===1){m.fill(1);return {h,m}}
  const sq=v.map(x=>x*x%p),bins=new Int32Array(p),stamp=new Int32Array(p);let id=0;
  for(let r=0;r<g;r++)for(let s=0;s<g;s++){let k=(r%h)*h+s%h;if(m[k]===Math.min(d*d,2*d))continue;id++;let max=m[k];for(let i=r;i<T;i+=g)for(let j=s;j<T;j+=g){let x=(v[i]+sq[j])%p;if(stamp[x]!==id){stamp[x]=id;bins[x]=0}max=Math.max(max,++bins[x])}m[k]=max}
  let o={h,m};cache.set(k,o);return o
 }
 function solve(s,t){
  let rem=core.slice(),groups=[];
  while(true){let best=null;const hs=[...new Set(rem.flatMap(p=>powers(vs.get(p).length)))];
   for(const h of hs){let cut=rem.filter(p=>vs.get(p).length%h===0),keep=rem.filter(p=>vs.get(p).length%h!==0),L=6n;for(const p of keep){let T=BigInt(vs.get(p).length);L=L/gcd(L,T)*T}
    let num=0n,den=1n;for(const p of cut){let T=vs.get(p).length,g=Number(gcd(L,BigInt(T))),d=T/g,{h:k,m}=maxima(p,g);let D=BigInt(d)**2n;num=num*D+BigInt(m[(s%k)*k+t%k])*den;den*=D;let x=gcd(num,den);num/=x;den/=x;if(num>=den)break}
    if(num<den&&(!best||cut.length>best.cut.length))best={cut,keep,h,cost:num+"/"+den};
   }
   if(!best)break;groups.push({h:best.h,cost:best.cost,cut:best.cut});rem=best.keep
  }
  return {s,t,groups,core:rem};
 }
 let all=[];for(let s=0;s<6;s++)for(let t=0;t<6;t++)if(s%3||t%3)all.push(solve(s,t));
 return all;
}
const core=[3,5,7,11,13,17,19,23,29,31,41,47,53,61,71,83,101,107,109,127,151,167,181,211,223,241,271,281,379,383,401,421,449,503,541,601,631,641,701,769,811,863,911,1009,1051,1087,1103,1201,1427];
console.log(JSON.stringify(exactCuts(core),null,2));
