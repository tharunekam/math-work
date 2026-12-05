"use strict";

function degree(f) { return f === 0n ? -1 : f.toString(2).length - 1; }
function bit(f, i) { return (f >> BigInt(i)) & 1n; }
function X(i) { return 1n << BigInt(i); }
function mod(f, m) {
  const n = degree(m);
  for (let d = degree(f); d >= n; d = degree(f)) f ^= m << BigInt(d-n);
  return f;
}
function gcd(a, b) {
  while (b) [a, b] = [b, mod(a, b)];
  return a;
}
function multiply(a, b) {
  let p = 0n;
  while (b) {
    const t = b & -b;
    p ^= a << BigInt(degree(t));
    b ^= t;
  }
  return p;
}
function power(a, n) {
  let p = 1n;
  while (n) {
    if (n % 2) p = multiply(p,a);
    n = Math.floor(n/2);
    if (n) a = multiply(a,a);
  }
  return p;
}
function deriv(f) {
  let p=0n;
  for (let i=1; i<=degree(f); i+=2) if (bit(f,i)) p |= X(i-1);
  return p;
}
function removeZero(f) { return f >> BigInt(degree(f & -f)); }
function minpoly(a,m) {
  if (m === 1n) return 1n;
  let z=1n;
  const basis = new Map();
  a=mod(a,m);
  for (let i=0; i<=degree(m); ++i) {
    let v=z, rel=X(i);
    while (v && basis.has(degree(v))) {
      const [old,relation]=basis.get(degree(v));
      v^=old; rel^=relation;
    }
    if (!v) return rel;
    basis.set(degree(v),[v,rel]);
    z=mod(multiply(z,a),m);
  }
  throw Error("missing minimal polynomial");
}
const branchCache=new Map();
function branches(f) {
  if (branchCache.has(f)) return branchCache.get(f);
  let critical=deriv(f);
  if (!critical) throw Error("inseparable map");
  if (!(f&1n)) critical=removeZero(critical);
  const result=removeZero(minpoly(f,critical));
  branchCache.set(f,result);
  return result;
}
function includesRoots(ground, subset) {
  if (subset===1n) return true;
  let r=mod(ground,subset);
  for(let power=1; power<degree(subset); power*=2) r=mod(multiply(r,r),subset);
  return r===0n;
}
function outerFromInner(g,v) {
  let outer=0n;
  const f=degree(v);
  while (g) {
    let r=degree(g);
    if (r%f) return null;
    const i=r/f;
    outer|=X(i);
    g^=power(v,i);
  }
  return outer;
}
function oddOuter(g,j) {
  const m=degree(g), f=m/j;
  let v=X(f);
  for (let i=f-1;i>=0;--i)
    if (bit(g^power(v,j),(j-1)*f+i)) v^=X(i);
  const outer=outerFromInner(g,v);
  if (m<=20) {
    let brute=null;
    for(let h=0;h<2**f;++h) {
      const z=outerFromInner(g,X(f)|BigInt(h));
      if(z!==null && degree(z)===j && bit(z,j-1)===0n) {
        if(brute!==null) throw Error("normalized root not unique");
        brute=z;
      }
    }
    if (brute!==outer) throw Error("approximate-root mismatch");
  }
  return outer;
}
function possibleIndices(g,k,ground,d) {
  const w=(d-1)&-(d-1);
  const m=degree(g), s=degree(deriv(g)), remaining=[];
  for (let j=2;j<=m;++j) {
    if(m%j) continue;
    const f=m/j;
    if(f<k) continue;
    if(j%2===0 && s>m-f-1) continue;
    if(j%2===0 && 2*(w-1)*(j-1)<d-1) continue;
    let outer;
    if(f===1) outer=g;
    else if(k>0 && f<2*k) {
      const v=g & (X(f+1)-1n);
      if(degree(v)!==f) continue;
      outer=outerFromInner(g,v);
    } else if(j%2) outer=oddOuter(g,j);
    else { remaining.push(j); continue; }
    if (outer===null || gcd(outer,deriv(outer))!==1n) continue;
    if (includesRoots(ground,branches(outer))) remaining.push(j);
  }
  return remaining;
}
function artinSchreierPossible(g, addTraceInput) {
  const m=degree(g), h=Math.ceil(Math.log2(m));
  let common=0n;
  for(let a=1;a<=m && common!==1n;a+=2) {
    let poly=(a===1 && addTraceInput ? 1n : 0n);
    for(let e=a,v=0;e<=m;e*=2,++v) if(bit(g,e)) poly^=X(2**(h-v));
    common=gcd(common,poly);
  }
  return common===0n || degree(removeZero(common))>0;
}
function isPrime(n) {
  if(n<2) return false;
  for(let p=2;p*p<=n;p++) if(n%p===0) return false;
  return true;
}
function run(dMax,uMax) {
  const folded=[0n,1n], exceptional=new Set();
  for(let i=2;i<=Math.max(dMax,uMax);++i) folded.push(folded[i-1]^(folded[i-2]<<1n));
  for(let v=2;v<=dMax;v*=2) {exceptional.add(v+1);exceptional.add(v*v-v+1);}
  const rows=[], byResidue={};
  const total={pairs:0,branch:0,decomposition:0,either:0,decomposition_only:0,branch_only:0};
  for(let d=3;d<=dMax;d+=2) {
    if(exceptional.has(d)) continue;
    const ground=branches(folded[d]),m=(d-1)/2;
    for(let u=3;u<=Math.min(d,uMax);u+=2) {
      const k=(d-u)/2, g=folded[u]<<BigInt(k);
      const s=degree(deriv(g)), b=2*s>=m && gcd(ground,branches(g))===1n;
      const allowed=possibleIndices(g,k,ground,d), quadratic=artinSchreierPossible(g,true);
      const decomp=allowed.length===0;
      if ((2*s>=m || m%2) && quadratic) throw Error("quadratic contradiction");
      if ((2*d>3*u-1 || (isPrime(m)&&m>2&&k>=2)) && !decomp) throw Error("range contradiction");
      ++total.pairs;
      if(b) ++total.branch;
      if(decomp) ++total.decomposition;
      if(b||decomp) {++total.either;byResidue[u]=(byResidue[u]||0)+1;}
      if(decomp&&!b) ++total.decomposition_only;
      if(b&&!decomp) ++total.branch_only;
      rows.push([d,u,m,s,allowed.join("|"),+quadratic,+b,+decomp,+(b||decomp)]);
    }
  }
  return {rows,total,byResidue};
}


if (require.main === module) {
  const fs=require("node:fs"), path=require("node:path");
  const [maxD="255", maxU="63", out="."]=process.argv.slice(2);
  const result=run(Number(maxD),Number(maxU));
  fs.mkdirSync(out,{recursive:true});
  const header="D,u,M,deg_G_prime,possible_outer_indices,trace_quadratic_on_input_side,branch_criterion,decomposition_criterion,either\n";
  fs.writeFileSync(path.join(out,"decomposition-pairs.csv"),header+result.rows.map(r=>r.join(",")).join("\n")+"\n");
  fs.writeFileSync(path.join(out,"decomposition-summary.json"),JSON.stringify({maxD:+maxD,maxU:+maxU,total:result.total,byResidue:result.byResidue},null,2)+"\n");
  console.log(JSON.stringify(result.total));
}
