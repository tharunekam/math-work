function verifyOptionalGate(boards, optionalPairedGate, exactAdditionalCount) {
  let physical = 0, levels = 0, exact = 0, bigMasks = 0, directComparisons=0, checkedArea=0;
  for (const [id,board] of boards.entries()) {
    const {side,tiles}=board;
    const stamps=new Uint8Array(side*side);
    for(const [k,x,y,w,h] of tiles) {
      if(w*h!==k*(k+1)||x<0||y<0||x+w>side||y+h>side)throw Error("Bad shape");
      for(let row=y;row<y+h;row++)for(let c=x;c<x+w;c++)
        if(++stamps[row*side+c]!==1)throw Error("Overlap");
    }
    if(stamps.some(v=>v!==1))throw Error("Empty cell");
    checkedArea+=stamps.length;
    for (const transpose of [false,true]) {
      const sched=tiles.map(([k,x,y,w,h])=>transpose?[k,x,h,w]:[k,y,w,h]).sort((a,b)=>a[1]-b[1]);
      const labels=new Set(tiles.map(v=>v[0]));
      const extras=id%2===0?35:7;
      for(let i=1,added=0;added<extras;i++)if(!labels.has(i)){labels.add(i);added++;}
      const pool=[...labels].sort((a,b)=>b-a);
      const big=pool.length>52;
      if(big)bigMasks++;
      let rem=big?(1n<<BigInt(pool.length))-1n:2**pool.length-1;
      let left=side*side;
      const gate=optionalPairedGate(side,side,pool);
      const seen=[];
      for(let i=0;i<sched.length;){
        const y=sched[i][1];
        while(i<sched.length&&sched[i][1]===y){
          const row=sched[i++];seen.push(row);
          const j=pool.indexOf(row[0]);
          rem-=big?1n<<BigInt(j):2**j;
          left-=row[2]*row[3];
        }
        const next=i<sched.length?sched[i][1]:side;
        if(!gate(rem,side-next,left,seen))throw Error("False rejection "+id+" "+y);
        levels++;
      }
      exact+=gate.statistics.exact;physical++;
    }
  }
  for(let seed=1;seed<=240;seed++){
    const vals=[...new Set(Array.from({length:8+(seed%5)},(_,i)=>1+(i*13+seed*17+(i*seed)%7)%38))].sort((a,b)=>a-b);
    const brute=new Map();
    for(let mask=0;mask<2**vals.length;mask++){
      let sum=0,c=0;
      for(let i=0;i<vals.length;i++)if(mask&2**i){sum+=vals[i]*(vals[i]+1); c+=Number(vals[i]%3===1);}
      brute.set(sum,Math.max(brute.get(sum)??-1,c));
    }
    const max=vals.reduce((s,k)=>s+k*(k+1),0);
    const probes=Array.from({length:12},(_,i)=>(31*seed+367*i)%(max+1));
    probes.push(...[...brute.keys()].filter((_,i)=>i%223===0),max,0);
    for(const area of probes){
      if(exactAdditionalCount(vals,area)!==(brute.get(area)??-1))throw Error("Count mismatch");
      directComparisons++;
    }
  }
  return {boards:boards.length,physical_orientations:physical,scanned_cells:checkedArea,row_levels:levels,
          exact_area_gate_calls_on_physical_levels:exact,bigint_physical_masks:bigMasks,exhaustive_area_budget_comparisons:directComparisons};
}
import fs from "node:fs";
import {optionalPairedGate,exactAdditionalCount} from "./optional_paired_diagonal_gate.mjs";
const boards=[0,250,500,750].flatMap(i=>JSON.parse(fs.readFileSync(new URL("../siss21/coordinates-"+i+".json",import.meta.url),"utf8")));
console.log(JSON.stringify(verifyOptionalGate(boards,optionalPairedGate,exactAdditionalCount),null,2));
