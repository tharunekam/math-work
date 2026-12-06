export function generateIntrinsicTables(primary) {
  const plus=(a,b)=>a||b?(a%3+b%3)%3+3*plus(Math.floor(a/3),Math.floor(b/3)):0;
  const neg=x=>plus(x,x),canon=x=>Math.min(x,neg(x)),span=(basis)=>{
    let pts=[0];for(const b of basis){const one=pts.map(x=>plus(x,b)),two=one.map(x=>plus(x,b));pts=pts.concat(one,two);}return pts;
  };
  const basis=[];
  for(const [d] of primary)if(!span(basis).includes(d))basis.push(d);
  if(basis.length!==3)throw Error('A signed 27-point primary must have ternary rank three');
  const phys=span(basis),raw=Array(27).fill(-1);
  for(const [d,t]of primary){const u=phys.indexOf(d),s=phys.indexOf(t);if(u<0||s<0)throw Error('Signed primary rows');raw[u]=raw[neg(u)]=s;}
  const axes=Array.from({length:26},(_,i)=>i+1).filter(x=>x===canon(x));
  const keys=new Set(),bank=[];
  for(let a=1;a<27;a++)for(let b=1;b<27;b++){if(b===a||b===neg(a))continue;const U=span([a,b]);
    for(let c=1;c<27;c++){if(U.includes(c))continue;const iso=span([a,b,c]),row=new Uint8Array(27);
      for(const d of axes){const j=canon(iso[d]);row[j]=iso[raw[d]];}
      const values=axes.map(d=>row[d]),key=String.fromCharCode(...values);if(!keys.has(key)){keys.add(key);bank.push(values);}
    }
  }
  if(bank.length!==3744)throw Error('Expected 3744 distinct balanced signed vector-plane templates, found '+bank.length);
  return {axes,bank,basis};
}