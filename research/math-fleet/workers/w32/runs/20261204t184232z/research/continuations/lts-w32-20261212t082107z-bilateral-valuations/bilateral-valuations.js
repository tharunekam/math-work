
const primes=[5n,13n,101n,1009n,10009n,100049n,1000033n,10000121n,100000037n];
const gaussian=[[1n,2n],[2n,3n],[1n,10n],[15n,28n],[3n,100n],[215n,232n],[408n,913n],[1261n,2900n],[529n,9986n]];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const pow=(z,e)=>{let r=[1n,0n];while(e--)r=mul(r,z);return r};
const N=([x,y])=>x*x+y*y;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const assert=(x,m)=>{if(!x)throw Error(m)};
const val=(x,p)=>{assert(x>0n,"zero norm");let a=0;while(x%p===0n){x/=p;a++}return a};
const pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
function run(g,e,sparse,control){
 const mask=(1<<g)-1, words=Array.from({length:mask+1},(_,i)=>i).filter(i=>!sparse||pop(i)===Math.floor(g/2));
 const rotate=x=>((x<<1)&mask)|(x>>(g-1));
 function points(sign){
  return words.map((w,j)=>{
   let tag=control?rotate(w):w;
   if(!sparse){if(tag===0)tag=1;if(tag===mask)tag^=1}
   // In the control only, rotate the negative side's radial assignment a second time.
   if(control&&sign<0)tag=rotate(tag);
   let scalar=1n,z=[1n,0n],a=[];
   for(let i=0;i<g;i++){
    const v=gaussian[i],b=(tag>>i)&1;a.push(b);if(b)scalar*=primes[i];
    z=mul(z,pow((w>>i)&1?[v[0],-v[1]]:v,e))
   }
   return {w,a,s:scalar,z:z.map(x=>x*scalar*BigInt(sign))}
  })
 }
 const A=points(1),B=points(-1);
 assert(new Set([...A,...B].map(p=>p.z.join(","))).size===A.length+B.length,"disjointness");
 const all=new Set(), maxFiber=[0,0],minPin=[A.length,B.length];let common=0n,edges=0,checks=0,ambiguous=0,exactDecoded=0,boundary=0,allRays=0;
 for(let side=0;side<2;side++){
  let P=side?B:A,T=side?A:B;
  for(const a of P){
   const f=new Map();
   for(const b of T){
    const L=N([a.z[0]-b.z[0],a.z[1]-b.z[1]]);
    let decoded=0,actual=a.w^b.w,extraCost=1n,knownCost=1n;
    for(let i=0;i<g;i++){
     const x=a.a[i],y=b.a[i],p=primes[i],l=val(L,p),opp=(actual>>i)&1,m=Math.min(x,y);
     if(opp&&Math.abs(x-y)<e)assert(l===x+y,"opposite strict");
     else if(opp&&Math.abs(x-y)>e)assert(l===e+2*m,"opposite far");
     else if(opp){assert(l>=e+2*m,"opposite boundary");if(!side)boundary++}
     else{assert(l>=e+2*m,"same orientation");if(x!==y)assert(l===e+2*m,"same unequal")}
     if(l<e){assert(opp&&l===x+y,"decoded mismatch");decoded|=1<<i;knownCost*=p**BigInt(y)}
     else if(opp){assert(x+y>=e,"unresolved mismatch");extraCost*=p**BigInt(Math.max(e-x,0));if(!side)ambiguous++}
     if(!side)checks++;
    }
    assert(b.s%(extraCost*knownCost)===0n,"weighted budget");
    if(decoded===actual&&!side)exactDecoded++;
    if(!side){all.add(L.toString());common=gcd(common,L);edges++}
    let entry=f.get(L);if(!entry){entry={decoded,knownCost,words:new Set(),count:0};f.set(L,entry)}
    assert(entry.decoded===decoded&&entry.knownCost===knownCost,"label decoding");
    entry.words.add(b.w);entry.count++;
   }
   const Tcap=T.reduce((m,x)=>m>x.s?m:x.s,1n);
   for(const x of f.values()){
    let cand=0;
    for(let sub=0;sub<=mask;sub++){if(sub&x.decoded)continue;let cost=x.knownCost;for(let i=0;i<g;i++)if((sub>>i)&1)cost*=primes[i]**BigInt(Math.max(e-a.a[i],0));if(cost<=Tcap)cand++}
    assert(x.words.size<=cand&&x.count<=2*cand,"fiber budget");
    if(e>=3)assert(x.count<=2,"high-power ray bound");
    maxFiber[side]=Math.max(maxFiber[side],x.count);allRays++;
   }
   minPin[side]=Math.min(minPin[side],f.size)
  }
 }
 return {g,e,sparse,control,n:A.length,K:all.size,minPin,maxFiber,edges,checks,ambiguous,exactDecoded,boundary,allRays,gcd:common.toString(),radius2:A.concat(B).reduce((m,x)=>m>N(x.z)?m:N(x.z),0n).toString()}
}
function main(){let rows=[];for(let g of [3,4,5,6,7])for(let e of [1,2,3])for(let sparse of [true,false])for(let control of [false,true])rows.push(run(g,e,sparse,control));return rows}

console.log(JSON.stringify(main(),null,2));
