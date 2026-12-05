'use strict';

// A coefficient row [A,B,C,D] denotes Ax^2+Bxy+Cy^2+D.
// The entries stay below 500, so each operation is exact in JavaScript.
const add = (u,v) => u.map((a,i) => a+v[i]);
const scale = (u,n) => u.map(a => n*a);
const subtract = (u,v) => add(u,scale(v,-1));
const product = (u,v) => [u[0]*v[0],u[0]*v[1]+u[1]*v[0],u[1]*v[1],0];
const constantOne = [0,0,0,1];
const f = {'-5':[1,0],'-4':[0,1]};
for (let h=-3; h<=2; h++) f[h] = add(f[h-1],f[h-2]);

// f[h] represents F_(k+h); split 2k+c into (k+a)+(k+b)+1.
function doubled(c) {
  const a=Math.floor((c-1)/2), b=c-1-a;
  return add(product(f[a],f[b]),product(f[a+1],f[b+1]));
}
const square = h => product(f[h],f[h]);
const E = [add(doubled(0),constantOne),add(doubled(0),square(-2)),
           add(doubled(0),square(-1)),add(doubled(-5),square(1)),
           add(doubled(-3),square(1)),add(doubled(-2),square(1)),add(doubled(1),constantOne)];
const O = [E[E.length-1],add(doubled(1),square(-1)),add(doubled(1),square(0)),
           add(doubled(0),square(1)),add(doubled(2),constantOne)];
function assert(condition) { if (!condition) throw Error('certificate failed'); }
function positiveForAll(row) {
  // Successive Fibonacci values satisfy y >= x >= 1. Substitute y=x+z.
  const [a,b,c,d]=row;
  return a+b+c>=0 && b+2*c>=0 && c>=0 && a+b+c+d>0;
}
const receipt={};
for (const [name,chain] of [['even',E],['odd',O]]) {
  const increments = chain.slice(1).map((v,i) => subtract(v,chain[i]));
  const margins = chain.slice(1).map((v,i) => subtract(scale(chain[i],9),scale(v,8)));
  assert(increments.every(positiveForAll));
  assert(margins.every((r,i) => name==='odd' && (i===1 || i===margins.length-1) ?
    positiveForAll(scale(r,-1)) : positiveForAll(r)));
  receipt[name]={polynomials:chain,increments,margins};
}

// Both representations for O[1] have the identical polynomial.
assert(subtract(O[1],add(doubled(-1),square(1))).every(x => x===0));
for (let k=6; k<9; k++) {
  const reps=[[[2*k,2]],[[2*k,k-2]],[[2*k,k-1]],[[2*k-5,k+1]],[[2*k-3,k+1]],[[2*k-2,k+1]],
              [[2*k+1,2]],[[2*k+1,k-1],[2*k-1,k+1]],[[2*k+1,k]],
              [[2*k,k+1]],[[2*k+2,2]]];
  assert(reps.every(options=>options.some(([s,t])=>s>=2 && t>=2 && (s%3!==0||t%3!==0))));
}

// F_13=233>145 and F_7^2=169>145 cover the remaining small inputs.
const F=[0,1];
for(let n=2;n<=14;n++) F.push(F[n-1]+F[n-2]);
assert(F[13]>145 && F[7]**2>145);
const small=new Set();
for(let s=2;s<=12;s++) for(let t=2;t<=6;t++) {
  if(s%3===0 && t%3===0) continue;
  const value=F[s]+F[t]**2;
  if(value<=145) small.add(value);
}
const sorted=[...small].sort((a,b)=>a-b);
const large=sorted.slice(1).map((b,i)=>[sorted[i],b]).filter(([a,b])=>8*b>9*a);
const evenPairs=Array.from({length:4},(_,i)=>[F[2*(i+3)]-F[i+2]**2,F[2*(i+3)]+1]);
const oddPairs=Array.from({length:3},(_,i)=>[F[2*(i+3)+1]+F[i+2]**2,F[2*(i+3)+1]+F[i+3]**2]);
const exceptional=large.filter(p=>![...evenPairs,...oddPairs].some(q=>q[0]===p[0]&&q[1]===p[1]));
assert(JSON.stringify(exceptional)===JSON.stringify([[2,3],[3,4],[4,5],[5,6],[6,7],[12,14],[22,25]]));
receipt.small={indices:[2,12,2,6],values:sorted,largeRatios:large,evenPairs,oddPairs,exceptional};
console.log(JSON.stringify(receipt,null,2));
