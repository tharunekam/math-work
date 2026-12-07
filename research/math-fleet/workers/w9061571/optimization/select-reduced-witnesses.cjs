// Deterministically reproduce the two sparse row selections, then recheck their arithmetic independently.
"use strict";
function greedyYs(maxY) {
 const M=1000000,V=maxY;const phi=Uint32Array.from({length:V+1},(_,i)=>i);
 for(let p=2;p<=V;p++)if(phi[p]===p)for(let j=p;j<=V;j+=p)phi[j]-=phi[j]/p;
 const goal=new Uint8Array(M+1).fill(2);goal[0]=goal[1]=0;
 for(const n of [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285,3,5,480])goal[n]=1;
 const tri=[];for(let z=1;z*(z+1)/2<=M;z++)tri.push(z*(z+1)/2);
 const active=new Uint8Array(M+1), count=new Uint8Array(M+1), inc=new Uint8Array(M+1),mark=new Uint32Array(M+1);
 let trial=0;const selected=[], cert=[], heap=[];
 function compare(a,b){return a.g>b.g||(a.g===b.g&&a.y<b.y)}
 function insert(v){let i=heap.length;heap.push(v);while(i){const j=(i-1)>>1;if(!compare(v,heap[j]))break;heap[i]=heap[j];i=j;}heap[i]=v}
 function take(){const result=heap[0], x=heap.pop();let i=0;while(i*2+1<heap.length){let j=i*2+1;if(j+1<heap.length&&compare(heap[j+1],heap[j]))j++;if(!compare(heap[j],x))break;heap[i]=heap[j];i=j;}if(heap.length)heap[i]=x;return result}
 let calls=0;let total=0;
 function gain(r,push){trial++;calls++;let sum=0;
  for(const k of r.ks)if(!active[k]){
   if(push)active[k]=1;
   for(let j=0;j<tri.length;j++){
    const n=k+tri[j];if(n>M)break;if(count[n]===goal[n])continue;
    if(push) {count[n]++;sum++;continue}
    if(mark[n]!==trial) {mark[n]=trial;inc[n]=0}
    if(count[n]+inc[n]<goal[n]){inc[n]++;sum++}
   }
  }
  return sum;
 }
 for(let y=1;y<=V;y++){const s=y*phi[y];if(s>M)continue;const ks=[];
  for(let x=0;x**4+s<=M;x++)ks.push(x**4+s);
  const r={y,ks,g:0,last:0}; r.g=gain(r,false);insert(r)
 }
 let left=2*(M-1)-18;
 while(left>0&&heap.length){const x=take();
  if(x.last===selected.length){if(!x.g)throw Error("coverage exhausted with "+left+" left");
   const g=gain(x,true);if(x.g!==g)throw Error("score mismatch");selected.push(x.y);cert.push(g);left-=g;continue}
  x.g=gain(x,false);x.last=selected.length;insert(x)
 }
 for(let n=0;n<=M;n++)if(count[n]!==goal[n])throw Error("bad "+n);
 let bases=0;for(const x of active)bases+=x;
 return {ys:selected,count:selected.length,distinctBases:bases,calls,gains:cert,largest:Math.max(...selected)};
}
function chooseWitnesses(orderMode,seed,keep) {
 const M=1000000, phi=Uint32Array.from({length:2001},(_,i)=>i);
 for(let p=2;p<phi.length;p++)if(phi[p]===p)for(let j=p;j<phi.length;j+=p)phi[j]-=phi[j]/p;
 const min= new Uint8Array(M+1).fill(2); min[0]=0;min[1]=0;
 for(const n of [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285,3,5,480])min[n]=1;
 const ys=[]; const mult=new Uint16Array(M+1);
 for(let y=1;y<phi.length;y++){const s=y*phi[y];if(s>M||!keep.has(y))continue;
  const ks=[];for(let x=0;x**4+s<=M;x++){const k=x**4+s;ks.push(k);mult[k]++}
  ys.push({y,ks});
 }
 let selected=new Set(ys.map(r=>r.y));const count=new Uint16Array(M+1);
 const tri=[];for(let z=1;z*(z+1)/2<=M;z++)tri.push(z*(z+1)/2);
 for(let k=0;k<=M;k++)if(mult[k])for(const t of tri){const n=k+t;if(n>M)break;count[n]++}
 for(let n=2;n<=M;n++)if(count[n]<min[n])throw Error("initial gap "+n);
 let R=seed|0;const rand=()=>{R^=R<<13;R^=R>>>17;R^=R<<5;return R>>>0};
 if(orderMode==="descending")ys.reverse();else if(orderMode==="random") for(let i=ys.length-1;i>0;i--){const j=rand()%(i+1);[ys[i],ys[j]]=[ys[j],ys[i]]}else if(orderMode==="large-plus-jitter")ys.forEach(r=>r.rank=r.y+(rand()%400)),ys.sort((a,b)=>b.rank-a.rank);
 const removed=new Uint32Array(47000);
 for(const {y,ks} of ys){let used=0,ok=true;
  outer:for(const k of ks)if(mult[k]===1)for(const t of tri){const n=k+t;if(n>M)break;
   if(count[n]<=min[n]){ok=false;break outer}removed[used++]=n;--count[n]}
  if(ok){selected.delete(y);for(const k of ks)--mult[k]}
  else while(used)++count[removed[--used]];
 }
 let pop=0,S=0;for(let k=0;k<=M;k++){if(mult[k])pop++;S+=count[k];if(count[k]<min[k])throw Error("prune gap "+k)}
 const list=[...selected].sort((a,b)=>a-b);
 return {mode:orderMode,seed,count:list.length,multiplicityTotal:S,distinctBases:pop,ys:list,maximum:list[list.length-1]};
}
function verifyWitnessBitsets(selected) {
  function gcd(a,b){while(b){const d=a%b;a=b;b=d}return a}
  const N=1000000, a=new Uint8Array((N>>3)+1), seen=new Set(), ex=[2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285];
  if(new Set(selected).size!==selected.length)throw Error("duplicate witness input");
  for(const y of selected) {
    if(!Number.isInteger(y)||y<1||y>2000)throw Error("bad y");
    let cop=0;for(let j=0;j<y;j++)if(gcd(j,y)===1)cop++;
    for(let x=0;x**4+y*cop<=N;x++){const k=x**4+y*cop;seen.add(k);a[k>>3]|=1<<(k&7)}
  }
  let hex="";for(let i=a.length-1;i>=0;i--)hex+=a[i].toString(16).padStart(2,"0");
  const basis=BigInt("0x"+hex),full=(1n<<BigInt(N+1))-1n,requiredOne=full^3n;
  let requiredTwo=requiredOne;for(const n of [...ex,3,5,480])requiredTwo&=~(1n<<BigInt(n));
  let one=0n,two=0n,rows=0;
  for(let z=1;z*(z+1)/2<=N;z++){const v=(basis<<BigInt(z*(z+1)/2))&full;two|=one&v;one|=v;rows++}
  if((one&requiredOne)!==requiredOne||(two&requiredTwo)!==requiredTwo)throw Error("uncovered finite theorem");
  return {minimum_n:2,maximum_n:N,basis_population:seen.size,triangular_rows:rows,y_count:selected.length,
     independent_totients:"direct Euclidean gcd",one_site_gap_count:0,two_distinct_z_required_gap_count:0,
     singleton_exceptions:ex,same_z_separately_proved:[3,5,480]};
}
const cap=Number(process.argv[2]||2000);
if(cap!==2000&&cap!==827)throw Error("Choose cap 827 or 2000");
const start=greedyYs(cap);
const result=chooseWitnesses("descending",1,new Set(start.ys));
console.log(JSON.stringify({witnesses:result.ys,verified:verifyWitnessBitsets(result.ys)},null,2));
