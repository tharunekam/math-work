"use strict";
const C2=n=>n*(n-1)/2, C3=n=>n*(n-1)*(n-2)/6;
function verify(A,label) {
 const n=A.length,dif=new Map(),pair=new Map(),trs=new Map();const abs=x=>x<0n?-x:x;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
   const d=abs(A[i]-A[j]),u=A[i]+A[j];
   if(!d)throw Error("coincident vertex");
   if(!dif.has(d))dif.set(d,[]);dif.get(d).push([i,j]);
   if(!pair.has(u))pair.set(u,[]);pair.get(u).push([i,j]);
 }
 const occ=new Array(n).fill(0);
 for(const reps of pair.values())if(reps.length>=3)for(const [i,j]of reps){occ[i]++;occ[j]++;}
 if(occ.some(x=>x>9))throw Error("popular pair degree");
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   const val=A[i]+A[j]+A[k],old=trs.get(val)||[],mask=(1n<<BigInt(i))|(1n<<BigInt(j))|(1n<<BigInt(k));
   if(old.some(x=>(x&mask)===0n))throw Error("six distinct inputs");
   old.push(mask);trs.set(val,old);
 }
 let predicted=0,high=new Set();const rich=[];
 for(const [d,r] of dif)if(r.length>=16) {
   if(dif.has(2n*d))throw Error("doubled rich gap");
   const m=r.length;
   for(const [i,j]of r){
     if(high.has(i)||high.has(j))throw Error("rich twin supports overlap");
     high.add(i);high.add(j);
   }
   for(let i=0;i<r.length;i++)for(let j=0;j<i;j++){
     const a=r[i].map(x=>A[x]).sort((x,y)=>x<y?-1:1),b=r[j].map(x=>A[x]).sort((x,y)=>x<y?-1:1);
     for(let side=0;side<2;side++)if(pair.get(a[side]+b[side]).length!==1)throw Error("nonunique same-side pair");
   }
   predicted+=C2(m)*(n-2*m)+4*C3(m);rich.push([d.toString(),m]);
 }
 const actual=C3(n)-trs.size,excess=actual-predicted;
 if(excess<0 || 2*excess>59*n*n || C3(n)>2*trs.size+38*n*n)throw Error("support formula");
 return {label,n,triples:C3(n),support:trs.size,rich,predicted,actual,excess};
}
function sheets(ns,singletons){
 const out=[];let base=10n**BigInt(ns.length+4);
 for(let j=0;j<ns.length;j++)for(let i=0;i<ns[j];i++){const x=base;out.push(x,x+10n**BigInt(j));base*=10n;}
 for(let i=0;i<singletons;i++){out.push(base);base*=10n;} return out;
}
const test=[
 [sheets([36],0),"one rich direction"],
 [sheets([21,18],9),"two rich directions and singletons"],
 [sheets([21,18,5],6),"mixed directions with five small twins"],
 [sheets([6,6,6,6,6,6],3),"only small twin classes"],
 [Array.from({length:24},(_,i)=>9n**BigInt(i)).flatMap(a=>[a,-a]),"symmetric pair-sum class"],
 [[0n,5n,12n,17n,33n,38n,45n],"four-edge centerless class"]
];
for(const [A,label] of test) console.log(JSON.stringify(verify(A,label)));
