// The normal coordinate is 0. Positive indices mark distinct tangent directions.
function spectralBlock(alpha) {
 const j=alpha.reduce((s,x)=>s+x,0), z=4-j, n=alpha.length+1, I=Array.from({length:n},(_,i)=>i), target=[z,...alpha], rows=I.slice(), columns=I.filter(i=>target[i]>0);
 const mult=v=>I.map(i=>v.filter(x=>x===i).length), same=(a,b)=>a.every((x,i)=>x===b[i]);
 const C=(i,j,k)=>{const t=[i,j,k].sort((x,y)=>x-y);if(t[0]||t[1]!==t[2])return -1;return t[1]};
 const occurrences=(v,t)=>same(mult(v),t);
 const B=rows.map(i=>columns.map(l=>{
   const a=Array(n).fill(0), want=target.map((v,k)=>v+ +(k===0)- +(k===i));
   for(const x of I)for(const y of I)for(const v of I)for(const w of I){
     if(!occurrences([x,y,v,w],want))continue;
     for(const h of I){
       const A=C(i,x,h),D=C(h,v,w);
       if(A>=0&&y===l&&occurrences([y,h,v,w],target))a[A]+=2;
       if(D>=0&&h===l&&occurrences([h,i,x,y],target))a[D]+=5;
       if(D>=0&&x===l&&occurrences([x,i,y,h],target))a[D]-=4;
     }
   }
   return a;
 }));
 return {alpha,rows,columns,B};
}
function det(A){if(!A.length)return 1;return A[0].reduce((s,a,j)=>s+(j%2?-1:1)*a*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0)}

const partitions = [[],[1],[2],[1,1],[3],[2,1],[1,1,1],[4],[3,1],[2,2],[2,1,1],[1,1,1,1]];
const sum = xs => xs.reduce((a,b)=>a+b,0);
const factorial = n => n < 2 ? 1 : n*factorial(n-1);
const multi = a => factorial(sum(a))/a.reduce((v,x)=>v*factorial(x),1);
const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
function need(condition, where) { if (!condition) throw Error(where); }
function polyDet(A) {
  if (!A.length) return [1];
  const out = Array(A.length+1).fill(0);
  for(let j=0;j<A.length;j++) {
    const sub = polyDet(A.slice(1).map(row=>row.filter((_,h)=>h!==j)));
    const sign = j%2 ? -1 : 1, a = A[0][j];
    sub.forEach((v,k)=>{out[k]+=sign*v*a[0];out[k+1]+=sign*v*sum(a.slice(1));});
  }
  return out;
}
function product(p,q) { const r=Array(p.length+q.length-1).fill(0);
  p.forEach((v,i)=>q.forEach((w,j)=>{r[i+j]+=v*w;})); return r; }
function gcd(a,b) { return b ? gcd(b,a%b) : Math.abs(a); }
function record(alpha) {
  const {rows,columns,B} = spectralBlock(alpha);
  if (sum(alpha)<4) {
    const base = B.map(row=>row.map(x=>x[0])), determinant = det(base);
    need(determinant!==0,'singular pure-axis diagonal');
    let maxNum = 0;
    for(const r of columns) {
      let num=0;
      for(const c of columns) for(const k of columns.slice(1)) {
        const replacement=base.map((row,i)=>row.map((old,h)=>h===r?B[i][c][k]:old));
        num+=Math.abs(det(replacement));
      }
      maxNum=Math.max(maxNum,num);
    }
    const denom=Math.abs(determinant), g=gcd(maxNum,denom);
    need(maxNum<=18*denom,'small-eigenvalue bound');
    const factors = sum(alpha)===0 ? [3,0] :
      sum(alpha)===1 ? [2,-6,-20] :
      sum(alpha)===2 ? [-28,16,8] : [-10,-26,68];
    let expected = factors;
    if(sum(alpha)===2 && alpha.length===2) expected=product(expected,[8,-24]);
    if(sum(alpha)===3 && alpha.length>=2) expected=product(expected,[12,-48]);
    if(sum(alpha)===3 && alpha.length===3) expected=product(expected,[16,-64]);
    need(eq(polyDet(B),expected),'isotropic determinant');
    return {alpha,pure_axis_determinant:determinant,perturbation_ratio:[maxNum/g,denom/g],
            isotropic_determinant:expected};
  }
  let identities=0;
  for (let k=1;k<=alpha.length;k++) {
    const lambda=alpha.map((_,i)=>+(i+1===k));
    const s=sum(alpha.map((x,i)=>x*lambda[i]));
    for(const i of rows) for(const [col,l] of columns.entries()) {
      const coefficient=B[i][col][k], al=alpha[l-1], ll=lambda[l-1];
      if(i===0) need(6*coefficient===multi(alpha)*al*(s-ll),'normal top coefficient');
      else {
        const beta=alpha.map((x,j)=>x-(j+1===i?1:0));
        need(3*coefficient===multi(beta)*2*(al-(i===l?1:0))*(3*lambda[i-1]+7*ll-2*s),
             'tangent top coefficient');
      }
      identities++;
    }
  }
  return {alpha,top_coefficient_identities:identities};
}

function bernsteinSigns(B, lower, upper, denominator) {
  const m = B.length, s = B[0][0].length-1;
  function choose(n,k) {
    if(k<0 || k>n) return 0;
    return k===0 || k===n ? 1 : choose(n-1,k-1)+choose(n-1,k);
  }
  function boxIndices(n) {
    if(!n) return [[]];
    const previous=boxIndices(n-1);
    return Array.from({length:m+1},(_,i)=>previous.map(t=>[i,...t])).flat();
  }
  function determinantPolynomial(M) {
    if(!M.length) return new Map([[Array(s).fill(0).join(),1n]]);
    const out=new Map();
    for(let j=0;j<M.length;j++) {
      const [constant,...linear]=M[0][j];
      const coefficients=[denominator*constant+lower*sum(linear),...linear.map(x=>(upper-lower)*x)];
      const sign=BigInt(j%2?-1:1);
      const minor=determinantPolynomial(M.slice(1).map(row=>row.filter((_,k)=>k!==j)));
      for(const [index,value] of minor) for(let k=0;k<=s;k++) {
        if(!coefficients[k]) continue;
        const exponent=s ? index.split(',').map(Number) : [];
        if(k) exponent[k-1]++;
        const key=exponent.join();
        out.set(key,(out.get(key)||0n)+sign*BigInt(coefficients[k])*value);
      }
    }
    return out;
  }
  const polynomial=determinantPolynomial(B), indices=boxIndices(s);
  const values=indices.map(q=>{
    let total=0n;
    for(const [index,value] of polynomial) {
      const alpha=s ? index.split(',').map(Number) : [];
      let scale=1n;
      for(let k=0;k<s;k++)
        scale*=BigInt(12*choose(q[k],alpha[k])/choose(m,alpha[k]));
      total+=scale*value;
    }
    return total;
  });
  return {count:values.length,negative:values.filter(x=>x<0n).length,positive:values.filter(x=>x>0n).length};
}

let contractionPatterns=0;
for (let n=2;n<=5;n++) {
  const I=Array.from({length:n},(_,i)=>i), weight=x=>+(x!==0);
  for(const h of I)for(const a of I)for(const b of I) {
    // These are the only components surviving the idempotent eigenbasis normal form.
    if([h,a,b].every(x=>x!==0) || [h,a,b].every(x=>x===0) ||
       ([h,a,b].filter(x=>x===0).length===1 && new Set([h,a,b]).size===2)) {
      const change=weight(a)+weight(b)-weight(h);
      need(change>=0,'filtration');
      if(change===0) need(h===a&&a===b&&b===0 || h!==0 && (a===0||b===0),'diagonal normal form');
      contractionPatterns++;
    }
  }
}
const boxes=[[-7,0,30],[-1,1,9],[0,1,6]].map(([lower,upper,denominator],index)=>{
  const signs=partitions.filter(alpha=>sum(alpha)<4).map(alpha=>{
    const {B}=spectralBlock(alpha), baseSign=Math.sign(det(B.map(row=>row.map(x=>x[0]))));
    const counts=bernsteinSigns(B,lower,upper,denominator);
    const right=baseSign>0?counts.positive:counts.negative;
    const wrong=baseSign>0?counts.negative:counts.positive;
    need(!wrong && (index===2 ? right>0 : right===counts.count),'Bernstein box');
    return {alpha,...counts};
  });
  return {lower,upper,denominator,open:index===2,signs};
});
console.log(JSON.stringify({coordinate_contractions:contractionPatterns,blocks:partitions.map(record),boxes},null,2));
