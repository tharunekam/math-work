import {cosets, multiply, power, projection} from './clebsch-digits.mjs';

export function image(C,T,a,offset,frob) {
  let occupied=0, doubled=0;
  for (let i=0; i<16; ++i) {
    const j=multiply(a,power(i,frob))^offset;
    if ((C>>i)&1) occupied |= 1<<j;
    if ((T>>i)&1) doubled |= 1<<j;
  }
  return 65536*occupied+doubled;
}

export function orientations(C,T,bank,value) {
  const sites=Array.from({length:16},(_,i)=>i).filter(i=>(T>>i)&1);
  const choices=sites.map(i=>cosets[0].filter(u=>cosets[bank].every(d=>{
    if (!((C>>(i^d))&1)) return true;
    const p=projection(d,u);
    return p===0 || p===value;
  })));
  const chosen=[];
  function visit(k) {
    if (k===sites.length) return 1;
    let leaves=0;
    for (const u of choices[k]) {
      const allowed=chosen.every((v,j)=>{
        const delta=sites[k]^sites[j], a=projection(delta,u), b=projection(delta,v);
        return a===0 || b===0 || a===b;
      });
      if (allowed) {
        chosen.push(u);
        leaves+=visit(k+1);
        chosen.pop();
      }
    }
    return leaves;
  }
  return visit(0);
}
