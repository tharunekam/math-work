#!/usr/bin/env node
// Check an explicit upper bound on the size of any cap of PG(6,3) through a fixed cap.
// A file contains "required", "optional", "cliques", and "upper" in original ternary coordinates.
import {readFileSync} from 'node:fs';
export function verifyPureCap(certificate) {
  const n=2187;
  function add(a,b) {
    let result=0;
    for(let i=0,place=1;i<7;i++,place*=3) {
      result+=place*((Math.floor(a/place)%3+Math.floor(b/place)%3)%3);
    }
    return result;
  }
  const minus=Array.from({length:n},(_,x)=>add(x,x));
  const rep=x=>Math.min(x,minus[x]);
  const all=Array.from({length:n-1},(_,i)=>i+1).filter(x=>rep(x)===x);
  if(all.length!==1093)throw new Error('projective order');
  const fixed=new Set(certificate.required);
  if(fixed.size!==certificate.required.length || [...fixed].some(x=>!all.includes(x)))throw new Error('invalid fixed point');
  function otherTwo(x,y) {return [rep(add(x,y)),rep(add(x,minus[y]))];}
  const cut=new Set();
  for(const x of fixed)for(const y of fixed)if(x<y)for(const s of otherTwo(x,y)) {
    if(fixed.has(s))throw new Error('the prescribed set already contains a projective line triple');
    cut.add(s);
  }
  const optional=new Set(all.filter(x=>!fixed.has(x)&&!cut.has(x)));
  const stated=new Set(certificate.optional);
  if(stated.size!==certificate.optional.length||stated.size!==optional.size||[...stated].some(x=>!optional.has(x)))throw new Error('secant complement');
  let checked=0;
  for(const clique of certificate.cliques) {
    if(!clique.length)throw new Error('empty class');
    for(let i=0;i<clique.length;i++) {
      const x=clique[i];
      if(!optional.delete(x))throw new Error('class partition');
      for(let j=0;j<i;j++) {
        if(!otherTwo(x,clique[j]).some(s=>fixed.has(s)))throw new Error('missing point on class pair');
        checked++;
      }
    }
  }
  if(optional.size!==0||fixed.size+certificate.cliques.length!==certificate.upper)throw new Error('upper bound');
  return {ambient_projective_points:all.length,required:fixed.size,eliminated_by_secants:cut.size,optional:stated.size,cliques:certificate.cliques.length,checked_clique_pairs:checked,upper:certificate.upper};
}
if (process.argv[1] && import.meta.url===new URL('file:'+process.argv[1]).href) {
  for(const f of process.argv.slice(2))console.log(f,JSON.stringify(verifyPureCap(JSON.parse(readFileSync(f,'utf8')))));
}
