#!/usr/bin/env node
// Low six bits are strictly eastern sites, bit 6 is the current center.
const plus=[4,1,6,1,2,0,6,3,6,2,4,5,2,0,2,4,4,3,3,1,2,0,2,4,4,4,6,3,6,0,2,2,4,1,5,1,2,0,4,5,4,2,4,3,4,0,2,2,4,3,3,1,2,0,2,4,2,4,6,3,6,0,2,2,4,5,6,3,3,3,6,6,1,5,6,4,3,2,6,4,4,5,6,6,3,2,6,4,1,5,6,6,5,2,6,4,4,5,6,3,3,5,6,2,1,5,4,4,4,2,6,4,4,5,6,6,3,2,6,4,1,5,6,6,5,2,6,4];
const minus=[1,1,0,1,0,2,0,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,2,0,0,1,1,0,0,0,2,0,0,1,0,0,0,0,2,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,2,1,0,3,3,7,0,5,5,1,0,5,3,4,0,2,2,1,0,6,3,4,0,2,5,1,0,5,6,4,0,2,2,1,0,3,3,7,0,5,5,1,0,5,6,4,0,2,2,1,0,6,3,4,0,2,5,1,0,5,6,4,0,2];
let checks=0;
for(let state=0;state<128;state++) {
  const s=state%64, b=Math.floor(state/64);
  for(const e of [0,1]) for(const nextCenter of [0,1]) {
    const y=(((s<<1)|b) ^ (s|(s>>1)|(e<<5))) & 63;
    const j=y+64*nextCenter, eastern=(s>>1)&1;
    const rise=Number(b===0 && nextCenter===1);
    if(eastern+plus[j]>b+5*rise+plus[state]) throw Error('upper budget invalid');
    if(b+minus[j]>eastern+5*rise+minus[state]) throw Error('lower budget invalid');
    checks+=2;
  }
}
if(Math.max(...plus)!==6 || Math.max(...minus)!==7) throw Error('endpoint invalid');
console.log(JSON.stringify({checks,upperEndpoint:6,lowerEndpoint:7}));
