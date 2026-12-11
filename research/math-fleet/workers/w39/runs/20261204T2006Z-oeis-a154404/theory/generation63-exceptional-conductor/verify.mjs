function regression(){
 const Qmax=18000,Tmax=5,L=3,Y=108,N=6;
 function assert(b,msg){if(!b)throw Error(msg)}
 function prime(q){if(q<2)return false;for(let d=2;d*d<=q;d++)if(q%d===0)return false;return true}
 function pow(a,n,q){let b=1;while(n){if(n%2)b=b*a%q;a=a*a%q;n=Math.floor(n/2)}return b}
 function pair(n,q){if(!n)return[0,1];let[a,b]=pair(Math.floor(n/2),q),c=a*((2*b-a+q)%q)%q,d=(a*a+b*b)%q;return n%2?[d,(c+d)%q]:[c,d]}
 function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
 const f=[0n,1n],C=[1n];for(let s=2;s<=Y;s++)f.push(f[s-1]+f[s-2]);for(let t=1;t<=Tmax;t++)C.push(C[t-1]*BigInt(4*t-2)/BigInt(t+1));
 let inventory=Array.from({length:Tmax+1},()=>[]),periodAudits=0,indexChecks=0;
 for(let q=101;q<=Qmax;q+=2)if(prime(q)&&[1,4].includes(q%5)){
   let x=0,y=1,P=0;do{[x,y]=[y,(x+y)%q];P++}while(x||y!==1);
   let a=1;while((a*a-a-1)%q!==0)a++;let b=(q+1-a)%q;
   let id=n=>{let[u,v]=pair(n,q);return !u&&v===1};
   let p=q-1;assert(id(p),"period divides q-1");for(let d=2;d*d<=q-1;d++)if((q-1)%d===0&&prime(d))while(p%d===0&&id(p/d))p/=d;
   if(p>1&&prime(p)&&id(1))p=1; // p may retain a prime divisor larger than sqrt(q-1).
   for(let d=2;d<=p;d++)if(p%d===0&&prime(d))while(p%d===0&&id(p/d))p/=d;
   assert(p===P,"period audit");periodAudits++;
   for(let T=1;T<=Tmax;T++){let H=T*2**L,J=0;
     for(let j=0;j<=L;j++){let R=T*2**j;for(let k=2*R+1;k<4*R;k+=2){
       let split=(q-1)%(2*k)===0&&pow(a,(q-1)/k,q)===1&&pow(b,(q-1)/k,q)===1;
       let alt=(q-1)%(2*k)===0&&((q-1)/P)%k===0;
       assert(split===alt,"splitting test");indexChecks++;if(split)J=Math.max(J,k)
     }}
     if(J)inventory[T].push({q,J,P})
   }
 }
 let rows=[],conductorPairs=0,subproductChecks=0,crtScenarios=0,crtSteps=0,crtSkips=0,shiftChecks=0,weightedChecks=0;
 for(let T=1;T<=Tmax;T++){
   let H=T*2**L,qs=inventory[T].sort((a,b)=>b.J-a.J||a.q-b.q).slice(0,N).sort((a,b)=>a.q-b.q);
   assert(qs.length===N,"not enough prime supply");let maxMask=(1<<N)-1,prod=[1n],den=qs.reduce((z,o)=>z*BigInt(o.q),1n);
   for(let i=1;i<=maxMask;i++)prod.push(qs.reduce((z,o,j)=>i&(1<<j)?z*BigInt(o.q):z,1n));
   let ds=new Set([4n,8n,9n,15n]);for(let i=1;i<=maxMask;i++){ds.add(prod[i]);ds.add(2n*prod[i]);ds.add(4n*prod[i]);}
   let dsInfo=[...ds].map(d=>{let j=qs.findIndex(o=>d%BigInt(o.q)===0n);return{d,mask: (2n*den)%d===0n?1<<j:0}});
   for(let {d,mask} of dsInfo){for(let i=0;i<=maxMask;i++)if(!(mask&i)){assert((2n*prod[i])%d!==0n,"conductor divides a permitted subproduct");subproductChecks++}}
   let dels=new Set([0]);for(let u of dsInfo)for(let v of dsInfo){
     let mask=u.mask|v.mask;assert((2n*prod[maxMask^mask])%u.d!==0n&&(2n*prod[maxMask^mask])%v.d!==0n,"joint conductor avoidance");conductorPairs++;dels.add(mask);
     let loss=qs.reduce((z,o,j)=>mask&(1<<j)?z+BigInt(o.J)*den/BigInt(o.q):z,0n);assert(loss*BigInt(qs[0].q)<=8n*BigInt(H)*den,"mass loss");weightedChecks++;
   }
   for(let m=1;m<=T;m++)for(let parity=0;parity<2;parity++){
     let ix=4*T+4;while(Number((f[ix]+C[m]+1n)%2n)!==parity)ix++;
     const h=f[ix]+C[m],all=[];for(let s=2;s<=Y;s++)for(let t=1;t<=T;t++)if(s!==ix||t!==m){
       let z=f[s]+C[t];assert(z!==h,"protected collision");let w=1n;for(let p of [3n,5n,7n,11n,13n,17n,19n,23n])w*=((h-z)%p===0n?p-1n:p-2n);all.push({z,w})
     }
     for(let del of dels){crtScenarios++;let M=2n,R=BigInt(parity),live=all.filter(o=>(o.z+1n)%2n===BigInt(parity));
       for(let i=0;i<N;i++){if(del&(1<<i))continue;let {q,J}=qs[i],Q=BigInt(q),weight=live.reduce((v,o)=>v+o.w,0n);if(!weight)break;
         let bins=new Map();for(let o of live){let r=Number(o.z%Q);bins.set(r,(bins.get(r)||0n)+o.w)}
         let hr=Number(h%Q);if((bins.get(hr)||0n)*4n>weight){crtSkips++;continue}
         assert(J*bins.size<=T*(q-1),"support bound");let b=-1,bw=-1n;for(let [r,w] of bins)if(r!==hr&&w>bw){b=r;bw=w}
         assert(b>=0&&4n*BigInt(T)*(Q*bw-weight)>=BigInt(J)*weight,"contraction");
         let k=0n;while((R+M*k)%Q!==BigInt(b))k++;R+=M*k;M*=Q;
         live=live.filter(o=>Number(o.z%Q)!==b);assert(gcd(R-h,M)===1n,"protected gcd");
         let fresh=all.filter(o=>gcd(R-o.z,M)===1n);assert(fresh.length===live.length&&fresh.every((o,j)=>o===live[j]),"CRT audit");shiftChecks+=all.length;crtSteps++;
       }
       assert(2n*prod[maxMask^del]%M===0n,"modulus includes deleted prime");
       for(let {d,mask} of dsInfo)if(mask===0||(mask&del))assert(M%d!==0n,"final conductor exclusion");
     }
   }
   rows.push({T,candidates:inventory[T].length,selected:qs,conductorCount:dsInfo.length,deletionPatterns:dels.size});
 }
 return{status:"PASS",parameters:{Qmax,Tmax,L,Y,N},periodAudits,indexChecks,conductorPairs,subproductChecks,weightedChecks,crtScenarios,crtSteps,crtSkips,shiftChecks,rows};
}
console.log(JSON.stringify(regression(),null,2));
