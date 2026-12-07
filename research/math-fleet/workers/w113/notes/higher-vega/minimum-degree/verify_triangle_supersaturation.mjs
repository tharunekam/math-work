// Exact finite certificate for the local triangle inequality.
import assert from 'node:assert/strict';
const n=5, edge=(i,j)=>[2,3].includes(Math.abs(i-j));
const hinges=[];
for(let i=0;i<5;i++)for(const direction of [1,-1]){
  const p=Array(5).fill(0);
  p[i]=p[(i+direction+5)%5]=2;
  p[(i+2*direction+10)%5]=1;
  hinges.push(p);
}
const rows=[];
for(let i=0;i<n;i++)for(let b of [0,1])rows.push({a:Array.from({length:5},(_,j)=>+(j===i)),b,hinge:-1});
for(let i=0;i<10;i++)rows.push({a:hinges[i],b:2,hinge:i});
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b];}return a;}
function det(numbers) {
  const a=numbers.map(r=>r.map(BigInt)),k=a.length;
  let pivot=1n,sign=1n;
  for(let j=0;j<k-1;j++){
    let i=j;while(i<k&&a[i][j]===0n)i++;
    if(i===k)return 0n;
    if(i!==j){[a[j],a[i]]=[a[i],a[j]];sign=-sign;}
    const p=a[j][j];
    for(let r=j+1;r<k;r++)for(let s=j+1;s<k;s++)a[r][s]=(p*a[r][s]-a[r][j]*a[j][s])/pivot;
    pivot=p;
  }
  return sign*a[k-1][k-1];
}
function numerators(A,b) {
  return Array.from({length:5},(_,j)=>det(A.map((r,i)=>r.map((x,k)=>k===j?b[i]:x))));
}
const counts={systems:0,nonsingular:0,points:0,inBox:0,valid:0};
const zeros=new Set(),negative=new Set();
function evaluate(y,d,free,mask) {
  counts.points++;
  if(y.some(z=>z<0||z>d))return;
  counts.inBox++;
  const v=hinges.map(p=>p.reduce((s,x,i)=>s+x*y[i],0));
  if(free.some((h,i)=> (mask>>i)&1 ? v[h]>2*d : v[h]<2*d))return;
  counts.valid++;
  const E=y.reduce((s,x,i)=>s+x*y[(i+2)%5],0);
  assert(Number.isSafeInteger(100*d*d));
  const q=15*E+2*d*v.reduce((s,x)=>s+Math.max(0,2*d-x),0)-12*d*d;
  if(q<=0){const g=Number(y.reduce((a,x)=>gcd(a,BigInt(x)),BigInt(d)));
    const f=y.map(x=>x/g).join(',')+'/'+(d/g);
    (q===0?zeros:negative).add(f);}
}
function check(active){
  counts.systems++;
  const free=Array.from({length:10},(_,i)=>i).filter(h=>!active.some(a=>a.hinge===h));
  const k=active.length;
  const A=k===5?active.map(q=>q.a):[
    ...Array.from({length:5},(_,i)=>[...Array.from({length:5},(_,j)=>edge(i,j)?15:0),...active.map(q=>q.a[i])]),
    ...active.map(q=>[...q.a,...Array(k).fill(0)])
  ];
  let d=det(A);
  if(d===0n)return;
  counts.nonsingular++;
  const ab=active.map(q=>q.b), zero=Array(5).fill(0);
  const f=numerators(A,k===5?ab:[...zero,...ab]);
  const inc=k===5?[]:free.map(h=>numerators(A,[...hinges[h].map(x=>2*x),...Array(k).fill(0)]));
  let g=[...f,...inc.flat()].reduce(gcd,d);
  if(d<0n)g=-g;
  const den=Number(d/g), next=f.map(x=>Number(x/g)),v=inc.map(row=>row.map(x=>Number(x/g)));
  assert(den>0 && Number.isSafeInteger(den));
  assert(next.every(Number.isSafeInteger)&&v.flat().every(Number.isSafeInteger));
  for(let i=0;i<5;i++) assert(Number.isSafeInteger(Math.abs(next[i])+v.reduce((s,row)=>s+Math.abs(row[i]),0)));
  if(k===5){evaluate(next,den,[],0);return;}
  let prev=0;
  for(let j=0;j<2**free.length;j++){
    const mask=j^(j>>1);
    if(j){const ch=mask^prev,i=31-Math.clz32(ch),s=(mask&ch)?1:-1;
      for(let t=0;t<5;t++)next[t]+=s*v[i][t];}
    prev=mask;
    evaluate(next,den,free,mask);
  }
}
function extend(active,start){
  check(active);
  if(active.length===5)return;
  for(let j=start;j<rows.length;j++){
    if(j<10&&j%2===1&&active.includes(rows[j-1]))continue;
    extend([...active,rows[j]],j+1);
  }
}
extend([],0);
const receipt={counts,negative:[...negative].sort(),zeros:[...zeros].sort()};
console.log(JSON.stringify(receipt,null,2));
assert(receipt.negative.length===0);
