// Verify finite-field projection certificates against trace-one gaps.
// Run with: node verify-projection.cjs
"use strict";

function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

function quadraticField(p) {
  const squares = new Set(Array.from({length: p}, (_, x) => x*x % p));
  let nonsquare = 2;
  while (squares.has(nonsquare)) nonsquare++;
  const order = p*p-1;
  // x+y theta is encoded as x+p*y, with theta^2 = nonsquare.
  function add(a, b) {
    return (a%p+b%p)%p + p*((Math.floor(a/p)+Math.floor(b/p))%p);
  }
  function sub(a, b) {
    return (a%p-b%p+p)%p + p*((Math.floor(a/p)-Math.floor(b/p)+p)%p);
  }
  function polynomialMultiply(a, b) {
    const x=a%p, y=Math.floor(a/p), u=b%p, v=Math.floor(b/p);
    return (x*u+nonsquare*y*v)%p + p*((x*v+y*u)%p);
  }
  let powers = [];
  for (let candidate=p; candidate<=order; candidate++) {
    powers = [];
    let u=1;
    do {
      powers.push(u);
      u=polynomialMultiply(u, candidate);
    } while (u!==1);
    if (powers.length===order) break;
  }
  if (new Set(powers).size!==order) throw Error("Missing primitive element");
  const logs = new Int32Array(order+1);
  powers.forEach((v,i)=>{logs[v]=i;});
  const multiply=(a,b)=>a===0||b===0 ? 0 : powers[(logs[a]+logs[b])%order];
  const divide=(a,b)=>{
    if (b===0) throw Error("Division by zero in the recurrence");
    return a===0 ? 0 : powers[(logs[a]-logs[b]+order)%order];
  };
  return {p, order, nonsquare, powers, add, sub, multiply, divide};
}

function longestEmpty(field, u) {
  const {p,order,powers}=field;
  const marks=[];
  for (let i=0;i<order;i++) {
    if (2*(powers[u*i%order]%p)%p===1) marks.push(i);
  }
  if (marks.length!==p) throw Error("Wrong size of the trace-one line");
  return Math.max(...marks.map((v,i)=>(marks[(i+1)%p]+order-v)%order-1));
}

function directStep(field, table, u, i) {
  const {p,order,powers,add,multiply}=field;
  const x=powers[u*i%order], y=powers[(u*i*p)%order];
  // Descending exponents multiply the full truncated polynomial by 1+l_i.
  for (let a=Math.min(i+1,p-1);a>=0;a--) {
    for (let b=Math.min(i+1-a,p-1);b>=0;b--) {
      let value=table[a*p+b];
      if (a>0) value=add(value,multiply(x,table[(a-1)*p+b]));
      if (b>0) value=add(value,multiply(y,table[a*p+b-1]));
      table[a*p+b]=value;
    }
  }
}

function recurrenceStep(field, last, u, k) {
  const {p,order,powers,add,sub,multiply,divide}=field;
  const length=p-1+k;
  const dx=sub(powers[u*length%order],1);
  const dy=sub(powers[u*length*p%order],1);
  const next=new Int32Array(p);
  for (let a=Math.max(0,k-(p-1));a<=Math.min(k,p-1);a++) {
    const b=k-a;
    let numerator=0;
    if (a>0) {
      const prevWeight=powers[(u*(a-1+p*b))%order];
      numerator=multiply(dx,multiply(prevWeight,last[a-1]));
    }
    if (b>0) {
      const prevWeight=powers[(u*(a+p*(b-1)))%order];
      numerator=add(numerator,multiply(dy,multiply(prevWeight,last[a])));
    }
    const weight=powers[u*(a+p*b)%order];
    next[a]=divide(numerator,sub(weight,1));
  }
  return next;
}

function checkPrime(p) {
  const field=quadraticField(p);
  const maxR=Math.min(6,p-2);
  const rows=Array.from({length:maxR},(_,i)=>({
    r:i+1, length:2*(p-1)+i+1, certified:0, actual:0, missed:0
  }));
  let generators=0;
  for (let u=1;u<field.order;u++) {
    if (gcd(u,field.order)!==1) continue;
    generators++;
    const maxGap=longestEmpty(field,u);
    const table=new Int32Array(p*p);
    table[0]=1;
    for (let i=0;i<p-1;i++) directStep(field,table,u,i);
    let vector=new Int32Array(p);
    vector[0]=1;
    let alreadyZero=false;
    for (let k=1;k<=p-1+maxR;k++) {
      const length=p-1+k;
      directStep(field,table,u,length-1);
      vector=recurrenceStep(field,vector,u,k);
      let nonzero=false;
      for (let a=Math.max(0,k-(p-1));a<=Math.min(k,p-1);a++) {
        if (vector[a]!==table[a*p+k-a]) throw Error("Recurrence disagrees with direct expansion");
        if (vector[a]!==0) nonzero=true;
      }
      if (alreadyZero && nonzero) throw Error("Zero did not propagate");
      if (!nonzero) alreadyZero=true;
      const r=k-(p-1);
      if (r<=0) continue;
      const row=rows[r-1];
      if (nonzero) row.certified++;
      if (maxGap>=length) row.actual++;
      if (!nonzero && maxGap>=length) row.missed++;
      if (nonzero && maxGap<length) throw Error("Certificate contradicts direct field phases");
    }
  }
  return {p,nonsquare:field.nonsquare,generators,rows};
}

function main() {
  const fields=[5,7,11,13,17,19,23,29,31].map(checkPrime);
  return {
    field_count:fields.length,
    generator_count:fields.reduce((n,f)=>n+f.generators,0),
    generator_length_pairs:fields.reduce((n,f)=>n+f.generators*f.rows.length,0),
    false_positives:0,
    false_negatives:fields.reduce((n,f)=>n+f.rows.reduce((v,r)=>v+r.missed,0),0),
    fields
  };
}
module.exports = {gcd, quadraticField, longestEmpty, recurrenceStep};
if (require.main===module) console.log(JSON.stringify(main(),null,2));
