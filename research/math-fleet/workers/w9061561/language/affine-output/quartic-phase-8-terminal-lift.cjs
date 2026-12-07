"use strict";

// Every array entry is a bit mask for the known residue of a group boundary digit.
// A residue of zero modulo nine permits either decimal endpoint 0 or 9.
function seamProfiles(r, lower, sign, mod) {
  const profiles=[];
  for (let U=0; U<9; ++U) for (let z=0; z<9; ++z) {
    if (mod(r+20*U+20*z+8*sign,3)!==0) continue;
    let current=mod(r*r,9);
    const digits=[];
    const signed=[-5*r*U,-5*(10*U*U+r*z),-10*U*z,
      -(5*z*z+sign*(r/5)),-4*sign*U,-4*sign*z];
    for (const e of signed) {
      digits.push(current===0 ? 513 : 1<<current);
      current=mod(current+e,9);
    }
    if (current!==8 || !(digits[0]&(1<<lower))) throw new Error("phase 8 boundary inconsistency");
    profiles.push(digits);
  }
  return profiles;
}

function phase8(row, maxWidth, primitives) {
  const {mod,exact,unsignedSuffix}=primitives;
  const {s,r,digit}=row;
  const Y=2*s+1;
  if (r%5) throw new Error("phase 8 requires 5|r");
  const profile=new Map([-1,1].map(sign => [sign,seamProfiles(r,digit,sign,mod)]));
  let prior=1;
  let states=[[0,0,0,0,0,-1],[0,0,0,0,0,1]];
  const counts=[];
  for (let w=1; w<=maxWidth && states.length; ++w) {
    const q=10**w, cache=new Map(), next=[];
    function mask(e,b) {
      e=mod(exact(e),q);
      b=mod(exact(b),q);
      if (!cache.has(e)) {
        const maskByUnsigned=new Map();
        for (let d=0; d<10; ++d) {
          const value=unsignedSuffix(q,e,d);
          maskByUnsigned.set(value,(maskByUnsigned.get(value)||0)|(1<<d));
        }
        cache.set(e,maskByUnsigned);
      }
      return cache.get(e).get(b)||0;
    }
    for (const [u0,z0,b0,c0,a0,sign] of states) {
      for (let U=u0; U<q; U+=prior) {
        if (U%2===0 || U%5===0) continue;
        const first=unsignedSuffix(q,-5*r*U,digit);
        for (let A=a0; A<q; A+=prior) {
          if (A%2===0 || mod(exact(5*Y*A),q)!==first) continue;
          for (let z=z0; z<q; z+=prior) {
            if (z%2===0 || (z%5!==2 && z%5!==3)) continue;
            for (let B=b0; B<q; B+=prior) {
              if (B%5===0) continue;
              const m2=mask(-5*(10*U*U+r*z),5*(A*A+2*Y*B));
              if (!m2) continue;
              for (let C=c0; C<q; C+=prior) {
                if (C%5!==2 && C%5!==3) continue;
                const m3=mask(-10*U*z,2*(A*B+Y*C));
                if (!m3) continue;
                const m4=mask(-(5*z*z+sign*(r/5)),2*(B*B+2*A*C));
                if (!m4) continue;
                const m5=mask(-4*sign*U,8*B*C);
                if (!m5) continue;
                const m6=mask(-4*sign*z,8*C*C);
                if (m6 && profile.get(sign).some(p =>
                    (p[1]&m2)&&(p[2]&m3)&&(p[3]&m4)&&(p[4]&m5)&&(p[5]&m6))) {
                  next.push([U,z,B,C,A,sign]);
                }
              }
            }
          }
        }
      }
    }
    counts.push(next.length);
    states=next;
    prior=q;
  }
  return {...row,counts};
}
module.exports={phase8};
