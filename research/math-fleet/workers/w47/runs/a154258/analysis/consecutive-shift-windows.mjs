import assert from "node:assert/strict";

const fib = [0, 1];
while (fib.at(-1) <= 1010) fib.push(fib.at(-1) + fib.at(-2));
const eligible = (a,b) => a % 2 === 1 || b % 2 === 1;
const shifts = new Map();
for (let s=2;s<fib.length;s++) for (let t=2;t<fib.length;t++) {
  const h=fib[s]+fib[t]**2;
  if (h<=1003 && eligible(fib[s],fib[t])) shifts.set(h,[s,t]);
}
const starts = Array.from({length:1000},(_,x)=>x).filter(x=>
  [0,1,2,3,4].every(i=>shifts.has(x+i)));
assert.deepEqual(starts,[2,3]);
const six = Array.from({length:6},(_,i)=>[i+2,shifts.get(i+2)]);
const sqrtPrime = n => n>=2 && Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(d=>n%d!==0);
const y=1856, primeWindow=[];
for(let v=y-25;v<=y+3;v++)if(sqrtPrime(v))primeWindow.push(v);
assert.deepEqual(primeWindow,[1831,1847]);
const pairs = [];
for(const [p,t]of [[1831,5],[1847,4]]){
 const row=[];
 for(let e=0;e<4;e++){
  const [s,u]=e===0?[2*t-2,t-2]:[[2,t],[3,t],[4,t]][e-1];
  assert.ok(s>=2&&u>=2&&eligible(fib[s],fib[u])&&p+fib[s]+fib[u]**2===y+e);
  row.push([y+e,p,s,u]);
 }
 pairs.push(row);
}
const period=[];
let a=0,b=1;
do{period.push(a);[a,b]=[b,(a+b)%72]}while(a!==0||b!==1||period.length%3!==0);
assert.equal(period.length,24);
const modShifts=Array(72).fill(false);
for(let i=0;i<period.length;i++)for(let j=0;j<period.length;j++){
 if(eligible(period[i],period[j]))modShifts[(period[i]+period[j]**2)%72]=true;
}
const modularStart=[],largest=[];
for(let i=0;i<72;i++){
 let length=0;while(length<72&&modShifts[(i+length)%72])length++;
 if(length===18)modularStart.push(i);
 largest.push(length);
}
assert.equal(Math.max(...largest),18);
const signedIndices=[[-4,0],[-4,2],[-2,0],[-2,2],[2,0],[2,2],[4,0],[4,2],
 [5,0],[5,2],[4,3],[-2,4],[6,2],[2,4],[3,4],[4,4],[7,0],[7,2]];
for(const [i,[s,t]]of signedIndices.entries()){
 const a=s<0&&s%2===0?-fib[-s]:fib[Math.abs(s)], b=fib[t];
 assert.ok(Math.abs(a)%2===1||b%2===1);
 assert.equal(a+b*b,i-3);
}
console.log(JSON.stringify({starts,six,y,primeWindow,pairs,mod72Period:period.length,mod72Residues:modShifts.filter(Boolean).length,modularStart,signedIndices}));
