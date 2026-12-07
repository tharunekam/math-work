import {readFileSync} from "node:fs";
import {makePeriodicRows} from "./periodic_row_charges.mjs";
const totals={boards:0,cuts:0,axes:2,periods:[3,4,5,7]};
for(const n of [7,8,9,10]) {
  const {positives}=JSON.parse(readFileSync(new URL(`raw-oblong-global-order-${n}.json`,import.meta.url),"utf8"));
  for (const b of positives) {
    totals.boards++;
    for(const transpose of [false,true]) {
      const tiles=b.tiles.map(([k,x,y,w,h])=>transpose?[k,y,x,h,w]:[k,x,y,w,h]);
      const labels=tiles.map(t=>t[0]), feasible=makePeriodicRows(labels,b.side);
      for (const line of new Set(tiles.map(t=>t[2]))) {
        let remaining=0;const trace=[];
        for(let i=0;i<tiles.length;i++){
          const [k,,y,w,h]=tiles[i];
          if(y<=line)trace.push([k,y,w,h]);else remaining|=2**i;
        }
        if(!feasible(remaining,0,0,line,trace))throw Error("Lost complete square "+b.mask);
        totals.cuts++;
      }
    }
  }
}
console.log(JSON.stringify(totals));
