// Derived from W842 six-million.mjs (blob d32f73bdb6193f6ce80fa2dabba30f8bb6b202dd).
// Same affine-plane witness conditions; new endpoint range only.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [top,bottom,widthDiv]=process.argv.slice(2).map(Number);
const minA=400,maxA=1200;
const assert=(b,m)=>{if(!b)throw Error(m)};
assert(Number.isSafeInteger(top)&&Number.isSafeInteger(bottom)&&top>=bottom&&bottom>=4499059&&top<6000000&&widthDiv>=1800,'bounds');
const n=Math.floor(top/(minA+1))+1;
const prime=new Uint8Array(n+1).fill(1);prime[0]=prime[1]=0;
for(let p=2;p*p<=n;p++)if(prime[p])for(let k=p*p;k<=n;k+=p)prime[k]=0;
const prev=new Uint32Array(n+1);for(let i=2;i<=n;i++)prev[i]=prime[i]?i:prev[i-1];
const mod=(x,p)=>((x%p)+p)%p;
function inv(x,p){let a=p,b=mod(x,p),s=0,t=1;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[s,t]=[t,s-q*t]}assert(a===1,'inverse');return mod(s,p)}
function caps(e,m){
 const low=e-prev[Math.floor((e-3)/(minA+1))]-2,high=m-2;
 assert(low<=high,'empty interval');
 const least=new Uint16Array(high-low+1).fill(maxA+1);
 // Ascending smallest divisor marking, unlike the descending original.
 for(let d=4;d<=maxA;d++)for(let L=Math.ceil(low/d)*d;L<=high;L+=d)if(least[L-low]>d)least[L-low]=d;
 const sets=[];
 for(let a=minA;a<=maxA;a++){
  const q=prev[Math.floor((e-3)/(a+1))],start=e-q-2;
  if(start>high)continue;
  assert(prime[q]&&a*q<start&&start>=low,'field margin');
  const best=new Uint32Array(a);
  for(let L=start;L<=high;L++){
   if(least[L-low]<=a)continue;
   const d=L%3===0?3:L%2===0?2:1;
   const cap=Math.min(511*e,a*q*q-L,Math.floor(((a-d)*L-1)/d));
   const r=L%a;if(cap>best[r])best[r]=cap;
  }
  const c=Uint32Array.from({length:a},(_,h)=>best[mod(-3*h,a)]);
  sets.push({a,c,max:Math.max(...c)});
 }
 return sets;
}
function cover(sets,lo,hi){
 const first=Math.floor(lo/3)+1,last=Math.floor(hi/3);
 const active=sets.filter(s=>s.max>lo).map(s=>({...s,miss:Array.from({length:s.a},(_,i)=>i).filter(i=>s.c[i]<hi)}));
 active.sort((s,t)=>s.miss.length*t.a-t.miss.length*s.a||s.a-t.a);
 const [A,B,C]=active.filter(s=>prime[s.a]);assert(C,'three primes');
 const ab=A.a*B.a,period=ab*C.a,ib=inv(A.a,B.a),ic=inv(ab,C.a);
 let tested=0;
 for(const x of A.miss)for(const y of B.miss){const xy=x+A.a*mod((y-x)*ib,B.a);
  for(const z of C.miss){const r=xy+ab*mod((z-xy)*ic,C.a);
   for(let h=r+Math.ceil((first-r)/period)*period;h<=last;h+=period){tested++;
    if(!active.some(s=>s.c[h%s.a]>=3*h))return {tested,uncovered:3*h};
   }
  }
 }
 return {tested,uncovered:null};
}
const rows=[];let e=top,total=0;
while(e>=bottom){
 const m=Math.max(bottom,e-Math.floor(e/widthDiv)),sets=caps(e,m);
 const lo=399*m,hi=511*e,step=Math.ceil((hi-lo)/5);let tested=0,bands=0;
 for(let g=lo;g<hi;g+=step){const res=cover(sets,g,Math.min(hi,g+step));tested+=res.tested;bands++;
  if(res.uncovered!==null){console.log(JSON.stringify({top,bottom,widthDiv,rows,total,failed:{upper:e,lower:m,band:[g,Math.min(hi,g+step)],...res}},null,2));process.exit(1)}
 }
 rows.push({upper:e,lower:m,bands,tested});total+=tested;e=m-1;
}
console.log(JSON.stringify({top,bottom,widthDiv,rows,total,certified:true},null,2));
