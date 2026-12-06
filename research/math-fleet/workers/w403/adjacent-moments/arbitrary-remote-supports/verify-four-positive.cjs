'use strict';

// Each mask bit j represents actual exponent j+1. All arithmetic on weights is exact.
function maskExponents(mask, width) {
  const marks = [];
  for (let i = 0; i < width; i++) if (mask & (1 << i)) marks.push(i + 1);
  return marks;
}
function assert(condition, message) { if (!condition) throw Error(message); }
function rising(d, n) {
  let result = 1n;
  for (let j = 0; j < n; j++) result *= BigInt(d + j);
  return result;
}
function choose(n,k) {
  let value = 1n;
  for (let j=1;j<=k;j++) value=value*BigInt(n-j+1)/BigInt(j);
  return value;
}
function moment(d, marks) {
  let elements = [1n];
  for (const e of marks) {
    const next = [...elements, 0n], weight = 1n << BigInt(e);
    for (let j=0;j<elements.length;j++) next[j+1] += weight*elements[j];
    elements=next;
  }
  return elements.reduce((total,x,i)=>total+x*rising(d,i),0n);
}
function valuation(x) {
  if (x<0n) x=-x;
  assert(x>0n,'zero valuation');
  let n=0;
  while (!(x & 1n)) { x >>= 1n; n++; }
  return n;
}
function enumerateDirections(offsets, visit, directions = []) {
  if (directions.length===offsets.length) { visit(directions); return; }
  for (let v=1;v<=3;v++) enumerateDirections(offsets,visit,[...directions,v]);
}
function polynomial(d, offsets, velocities, base) {
  const moments=Array.from({length:offsets.length+1},(_,j)=>rising(d,j)*moment(d+j,base));
  const top=velocities.reduce((a,b)=>a+b,0), coeff=Array(top+1).fill(0n);
  for(let mask=0;mask<2**offsets.length;mask++){
    let k=0, u=0, v=0;
    for(let i=0;i<offsets.length;i++) if(mask & (1<<i)){k++;u+=offsets[i];v+=velocities[i];}
    coeff[v]+=moments[k]<<BigInt(u);
  }
  return coeff;
}
function inspectMinimum(d, offsets, velocities, base, coeff) {
  if(!offsets.length) return;
  const p=Math.min(...velocities), group=offsets.filter((_,i)=>velocities[i]===p);
  const sum=group.reduce((a,e)=>a+(1n<<BigInt(e)),0n), U=offsets.reduce((a,e)=>a+e,0);
  const reciprocalScaled=group.reduce((a,e)=>a+(1n<<BigInt(U-e)),0n);
  const k=offsets.length;
  assert(coeff[p]===BigInt(d)*moment(d+1,base)*sum,'minimum degree');
  assert(coeff[coeff.length-1]===rising(d,k)*moment(d+k,base)*(1n<<BigInt(U)),'top');
  assert(coeff[coeff.length-1-p]===rising(d,k-1)*moment(d+k-1,base)*reciprocalScaled,'top minus minimum');
}
function certificateBound(m,B,t=4) {
  const D=m+t, terms=2n**BigInt(m)+2n**BigInt(t);
  let C=0n;
  for (let i=0;i<=m;i++) C+=choose(m,i)*rising(1,i);
  for (let j=0;j<=t;j++) C+=choose(t,j)*rising(3,j)*moment(3+j,B);
  const K=BigInt((C-1n).toString(2).length), L=(terms-1n)*K;
  // Use the ceiling power form of the determinant bound, valid in odd dimensions too.
  return {m,B,t,dimension:D,coefficient_mass:C.toString(),bits:Number(K),band:L.toString(),bound:(BigInt(D)**BigInt(Math.ceil(D/2))*(L||1n)).toString()};
}
function verify() {
  const injections=[];
  const sets=Array.from({length:256},(_,i)=>maskExponents(i,8));
  for(let d=1;d<=16;d++){
    const vals=sets.map(s=>moment(d,s));
    assert(new Set(vals).size===256,'injectivity');
    for(let a=0;a<256;a++) for(let b=a+1;b<256;b++) {
      assert(valuation(vals[a]-vals[b])===valuation(BigInt(d))+valuation(BigInt(a^b))+1,'first differing bit');
    }
    injections.push(d);
  }
  const signature=new Set();
  let left=0,right=0;
  for(const base of [[],[7],[8],[7,8]]) for(let mask=0;mask<64;mask++){
    const offs=maskExponents(mask,6);
    enumerateDirections(offs,v=>{
      const poly=polynomial(1,offs,v,base);
      inspectMinimum(1,offs,v,base,poly);
      signature.add(poly.join(','));
      left++;
    });
  }
  for(const base of [[],[7],[8],[7,8]]) for(let mask=0;mask<64;mask++){
    const offs=maskExponents(mask,6);
    if(offs.length!==4) continue;
    enumerateDirections(offs,v=>{
      const poly=polynomial(3,offs,v,base);
      inspectMinimum(3,offs,v,base,poly);
      assert(!signature.has(poly.join(',')),'four positive profile');
      right++;
    });
  }
  let factorialPairChecks=0, retained=[];
  for(let n=1;n<=128;n++)for(let m=1;m<=132;m++){
    const a=rising(1,m), b=rising(1,n+2);
    if((a>>BigInt(valuation(a)))!==(b>>BigInt(valuation(b))))continue;
    factorialPairChecks++;
    const delta=valuation(BigInt(n+2))-valuation(BigInt(m));
    if(delta===1||delta===2) retained.push([m,n]);
  }
  assert(JSON.stringify(retained)==='[[3,2]]','empty-base endpoints');
  const ordinary=new Map();
  for(let m=0;m<4096;m++){const marks=maskExponents(m,12);ordinary.set(moment(1,marks),marks);}
  let samples=0, matches=0;
  for(const base of [[],[13],[13,14]]) for(let m=0;m<4096;m++){
    const marks=maskExponents(m,12);if(marks.length!==4)continue;
    samples++;if(ordinary.has(moment(3,[...base,...marks])))matches++;
  }
  assert(matches===0,'small direct census');
  return {status:'passed',injective_orders:injections,injection_pairs:16*256*255/2,
    positive_ordinary_polynomials:left,positive_exceptional_polynomials:right,matching_polynomials:0,
    empty_base_factorial_pairs:factorialPairChecks,empty_base_dyadic_survivors_before_previous_two_mark_theorem:retained,
    numeric_ordinary_values:ordinary.size,numeric_four_outlier_samples:samples,numeric_matches:matches,
    four_outlier_bound_examples:[certificateBound(3,[]),certificateBound(5,[1]),certificateBound(7,[20]),certificateBound(9,[18,24,31])],free_five_or_six_mark_bound_examples:[certificateBound(3,[],5),certificateBound(5,[],5),certificateBound(9,[],5),certificateBound(7,[],6)]};
}
if (typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(verify(),null,2));
