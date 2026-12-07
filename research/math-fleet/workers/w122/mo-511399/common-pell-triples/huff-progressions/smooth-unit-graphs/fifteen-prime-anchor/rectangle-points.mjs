import {root} from '../../../../projective-grids/complete-three-fibers.mjs';

const sieveModuli=[64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113];

export function recover(abc,anchors,limit=1000000) {
  const [a,b,c]=abc.map(BigInt),lead=a*b*c,quadratic=a*b+a*c+b*c,linear=a+b+c;
  const torsion=[-a*b,-a*c,-b*c], points=new Map();
  function add(x) {
    if (x<=0n || points.has(String(x))) return false;
    const value=(1n+a*x)*(1n+b*x)*(1n+c*x);
    const y=root(value);
    if (y*y!==value) return false;
    points.set(String(x),y);
    return true;
  }
  for (const x of anchors) if (!add(BigInt(x))) throw Error('non-square source input');
  if ((c-a-b)%(a*b)===0n) add((c-a-b)/(a*b));

  const permitted=sieveModuli.map(m=>{
    const M=BigInt(m),A=Number(a%M),B=Number(b%M),C=Number(c%M);
    const squares=new Uint8Array(m), ok=new Uint8Array(m);
    for (let y=0;y<m;y++) squares[y*y%m]=1;
    for (let x=0;x<m;x++) ok[x]=squares[(1+A*x)%m*((1+B*x)%m)%m*((1+C*x)%m)%m];
    return ok;
  });
  let wheel=1,residues=[0];
  for (let j=0;j<5;j++) {
    const modulus=sieveModuli[j], next=[];
    for (const residue of residues) {
      for (let x=residue;x<wheel*modulus;x+=wheel) if (permitted[j][x%modulus]) next.push(x);
    }
    residues=next;
    wheel*=modulus;
  }
  let hits=0;
  for (const r of residues) for (let x=r||wheel;x<=limit;x+=wheel) {
    let possible=true;
    for (let j=5;j<sieveModuli.length;j++) {
      if (!permitted[j][x%sieveModuli[j]]) {possible=false;break;}
    }
    if (possible) {hits++;add(BigInt(x));}
  }

  const bySize=(x,y)=>BigInt(x)<BigInt(y)?-1:BigInt(x)>BigInt(y)?1:0;
  const small=[...points.keys()].sort(bySize);
  let visits=0,passes=0;
  function acceptMonic(n,d) {
    if (d && n%(d*lead)===0n) add(n/(d*lead));
  }
  function translate(n,d) {
    visits+=4;
    acceptMonic(n,d);
    for (let i=0;i<3;i++) {
      const e=torsion[i], denominator=n-e*d;
      if (denominator===0n) continue;
      const numerator=e*denominator+(e-torsion[(i+1)%3])*(e-torsion[(i+2)%3])*d;
      acceptMonic(numerator,denominator);
    }
  }
  for (;;) {
    const before=points.size;
    const pool=[[0n,1n],...[...points].map(([x,y])=>[BigInt(x),y])];
    passes++;
    for (let i=0;i<pool.length;i++) {
      const [x,y]=pool[i], slope=3n*lead*x*x+2n*quadratic*x+linear, d=4n*y*y;
      translate(slope*slope-(quadratic+2n*lead*x)*d,d);
      for (let j=0;j<i;j++) {
        const [z,w]=pool[j], divisor=(x-z)**2n, offset=(quadratic+lead*(x+z))*divisor;
        for (const numerator of [y+w,y-w]) translate(numerator*numerator-offset,divisor);
      }
    }
    if (before===points.size) break;
  }
  return {hits,visits,passes,small,marks:[...points].map(([x,y])=>[x,String(y)]).sort((p,q)=>bySize(p[0],q[0]))};
}
