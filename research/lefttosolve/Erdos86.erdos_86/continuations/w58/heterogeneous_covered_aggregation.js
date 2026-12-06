"use strict";
const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const laws=[];
for(let weight=0;weight<=5;weight++){const atoms=[];
 for(let m=0;m<16;m++){let s=pc(m),w=s%2?weight:(s===2&&m!==3&&m!==12)?2*(5-weight):0;if(w)atoms.push([m,w]);}
 laws.push(atoms);}
let mixedPairs=0,momentTests=0;
for(const a of laws)for(const b of laws){mixedPairs++;
 const samples=[];for(const [m,u] of a)for(const [r,v] of b){const x=Array.from({length:4},(_,i)=>((m>>i)&1)+2*((r>>i)&1));samples.push([x,u*v]);}
 const W=1600;
 for(let f=0;f<16;f++)for(let g=0;g<16;g++){
  let e=0,h=0,q=0,t=0;const A=pc(f)/4,B=pc(g)/4;
  for(const [x,k] of samples){const y=x.map((w,i)=>((i<2?f:g)>>w)&1);q+=k*y[0]*y[1];t+=k*y[2]*y[3];
   const z=y.reduce((x,v)=>x+v,0);e+=k*(z===0);h+=k*(z===4);}
  if((e-h)!==W*(1-2*A)*(1-2*B)+q*(1-2*B)+t*(1-2*A))throw Error('opposite-pair independence');
  if(h<W*Math.max(0,2*A-1)*Math.max(0,2*B-1))throw Error('full lower bound');momentTests++;
 }}
console.log(JSON.stringify({mixedPairs,momentTests},null,2));
