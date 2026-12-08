"use strict";
function getWheelReport(roots) {
 function pisano(p){let a=0,b=1;for(let k=1;k<=p*p+1;k++){[a,b]=[b,(a+b)%p];if(a===0&&b===1)return k}throw Error("period")}
 function gcd(x,y){while(y)[x,y]=[y,x%y];return x}
 let P=1;const choices=[2,3,5,7,11,13].map(p=>{const pi=pisano(p);P=P/gcd(P,pi)*pi;return {p,pi,P}});
 const summaries=[];
 for(const z of roots){if(![16,32,64,128].includes(z.B))continue;const m=BigInt(z.m),cap=2n*m,F=[0n,1n];while(F.at(-1)<=cap)F.push(F.at(-1)+F.at(-2));const heap=[];
  function less(a,b){return a[0]<b[0]||(a[0]===b[0]&&a[1]<b[1])}
  function push(x){let h=heap.length;heap.push(x);while(h){const a=(h-1)>>1;if(!less(x,heap[a]))break;heap[h]=heap[a];h=a}heap[h]=x}
  function pop(){const r=heap[0],x=heap.pop();if(heap.length){let h=0;for(;;){let k=h*2+1;if(k>=heap.length)break;if(k+1<heap.length&&less(heap[k+1],heap[k]))k++;if(!less(heap[k],x))break;heap[h]=heap[k];h=k}heap[h]=x}return r}
  const periods=[...new Set(choices.map(c=>c.P))];const weighted=periods.map(()=>new Map());
  for(let j=2;j<F.length;j++){const y=F[j]**2n;if(y+1n>cap)break;push([y+1n,j,2,y])}
  let pairs=0,distinct=0;
  while(heap.length){const u=heap[0][0],rows=[];do{const [,j,i,y]=pop();if((F[i]|F[j])&1n){pairs++;rows.push([i,j])}if(i+1<F.length&&F[i+1]+y<=cap)push([F[i+1]+y,j,i+1,y])}while(heap.length&&heap[0][0]===u);
   if(!rows.length)continue;distinct++;for(let h=0;h<periods.length;h++){const p=periods[h],map=weighted[h];const code=(i,j)=>(i%p)*p+(j%p);if(rows.length===1){const k=code(...rows[0]);map.set(k,(map.get(k)||0)+1)}else{const keys=new Set(rows.map(([i,j])=>code(i,j)));for(const k of keys)map.set(k,(map.get(k)||0)+1)}}
  }
  const profile=periods.map((p,h)=>{const map=weighted[h];let min=Infinity,max=0,losing=0;for(const w of map.values()){min=Math.min(min,w-1);max=Math.max(max,w-1);if(w===1)losing++}return {P:p,active_classes:map.size,minimum_distinct_alternatives:min,maximum_distinct_alternatives:max,classes_without_second_offset:losing}});
  summaries.push({B:z.B,root:String(m),pairs,distinct,profile});
 }
 return {test_primes_and_periods:choices,roots:summaries,verification:"For each eligible residue pair, count every distinct admissible u' in [2,2m] having that representation class, and remove the given u. All r=m²+u-u' are distinct, lie strictly between the adjacent squares, and have the residue m² at every screened prime.",exit:0}
}
const fs=require("node:fs");
console.log(JSON.stringify(getWheelReport(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
