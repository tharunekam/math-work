// Finite parts of the complete local-solubility classification for signed total T.
const N = 210768;
function residue(x,m) { return ((x % m) + m) % m; }
function valuation(x,p,k) {
  if (x === 0) return k;
  let v=0;
  while (x%p===0) { x/=p; v++; }
  return v;
}

function test(t,p,k) {
  const m=p**k;
  const cube=Array.from({length:m},(_,x)=>((x*x)%m)*x%m);
  let hasSolution=false;
  for (let x=0;x<m;x++) for (let y=0;y<m;y++) {
    const z=residue(t-x-y,m);
    if (residue(cube[x]+cube[y]+cube[z]-t-N,m)!==0) continue;
    hasSolution=true;
    const dx=valuation(3*(x*x-z*z),p,k),dy=valuation(3*(y*y-z*z),p,k);
    const v=Math.min(dx,dy);
    if (2*v<k) return {kind:'lift',x,y,z,v};
  }
  return {kind:hasSolution?'refine':'empty'};
}

function auditOddPrime(p,k) {
  const m=p**k, rows=[];
  for (let t=0;t<m;t++) {
    const r=test(t,p,k);
    if(r.kind!=='refine') { rows.push({t,...r}); continue; }
    const children=[];
    for(let s=t;s<p**(k+2);s+=m) {
      const c=test(s,p,k+2);
      if (c.kind!=='lift') throw Error('incomplete exceptional residue');
      children.push({t:s,...c});
    }
    rows.push({t,kind:'lift-after-refinement',children});
  }
  const allowed=rows.filter(r=>r.kind!=='empty').map(r=>r.t);
  return {p,precision:k,allowed,rows};
}

// For v2(9N+9T-T^3)=3, the polynomial after division by 8 has
// residue T modulo 4, and every unit in that class has a Hensel witness.
function dyadicBoundary() {
  const witnesses=[];
  for (let t=1;t<8;t+=2) {
    const byResidue=new Map();
    for (let a=0;a<8;a++) for (let b=0;b<8;b++) {
      if(!((a|b)&1)) continue;
      const h=9*t*(a*a+a*b+b*b)-27*a*b*(a+b);
      if (residue(h-t,4)!==0) throw Error('r=1 boundary necessity');
      const da=9*t*(2*a+b)-27*(2*a*b+b*b);
      const db=9*t*(a+2*b)-27*(a*a+2*a*b);
      const v=Math.min(valuation(da,2,3),valuation(db,2,3));
      if (v<=1&&!byResidue.has(residue(h,8))) byResidue.set(residue(h,8),{a,b,v});
    }
    for(let h=t%4;h<8;h+=4) {
      if(!byResidue.has(h)) throw Error('r=1 Hensel witness missing');
      witnesses.push({t,h,...byResidue.get(h)});
    }
  }
  const signedTotalBoundary=[];
  for(let t=1;t<16;t+=2) {
    const K=9*N+9*t-t**3;
    if(valuation(K,2,5)===3 && residue(K/8-t,4)===0) signedTotalBoundary.push(t);
  }
  const rootsMod32=Array.from({length:16},(_,i)=>2*i+1).filter(t=>residue(9*N+9*t-t**3,32)===0);
  return {signedTotalBoundary,rootsMod32,witnesses};
}
const odd=[auditOddPrime(3,3),auditOddPrime(5,1),auditOddPrime(7,1)];
const expected=[[0,1,2,3,4,5,6,10,11,12,13,14,19,20,21,22,23],[0,1,2],[1,2,3,4,5,6]];
if(odd.some((r,i)=>String(r.allowed)!==String(expected[i]))) throw Error('odd-prime result mismatch');
const dyadic=dyadicBoundary();
if(String(dyadic.signedTotalBoundary)!=='7,9' || dyadic.rootsMod32.length!==4) throw Error('dyadic result mismatch');
console.log(JSON.stringify({N,odd,dyadic,density:{all:'17/252',odd:'17/126'}},null,2));
