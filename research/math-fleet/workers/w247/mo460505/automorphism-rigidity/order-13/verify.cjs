"use strict";
const witness=[[[2,17,33,36,45,51]],[[17,26,31,33,62,63]],[[2,4,32,37,38,47],[2,20,29,39,43,63]]];
function check(w){return w.map(B=>{const h=B.map(line=>Array.from({length:5},(_,i)=>line.filter(x=>2+13*i<=x&&x<=14+13*i).length));const bad=Array.from({length:5},(_,i)=>i+1).filter(i=>h.some(r=>r[i-1]===2));if(bad.length<2)throw Error('insufficient witnesses');return {blocks:B,intersectionSizes:h,badRayOrbits:bad}})}
process.stdout.write(JSON.stringify(check(witness),null,2)+'\n');
