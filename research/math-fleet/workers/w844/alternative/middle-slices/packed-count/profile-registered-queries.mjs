import {readFileSync} from "node:fs";
import {prepare, lowerBound} from "../replay.mjs";
function queryProfile(prepared,rows){
  const limits=[0,14,62,254,1022,4094,16382,65534,131071,262144],groups=limits.map(limit=>({limit,calls:0,bits:0,examples:[]}));
  let seed=0x257243;
  function save(A,S,p,l,h){
    const n=h-l, idx=limits.findIndex(limit=>n<=limit);
    if(idx<0||n<0)throw Error("bad slice");
    let g=groups[idx];g.calls++;g.bits+=n;seed=(Math.imul(1664525,seed)+1013904223)>>>0;
    const pos=g.calls<=10?g.calls-1:seed%g.calls;
    if(pos<10)g.examples[pos]={A,S,p,l,h,n};
  }
  let segments=0,primeRows=0;
  for(const [end,S,blocks] of rows){
    const start=end-S*blocks;
    for(let b=0;b<blocks;b++){
      segments++;const A=start+b*S;
      for(const {p,w,a,positive,negative} of prepared.primes){
        if(Math.floor(w/(2*A+1))<=p)break;
        if(p<17)continue;
        primeRows++;
        const cut=t=>Math.max(a,Math.min(prepared.y+1,Math.floor(w/(2*t+1))+1));
        const u=cut(A+S),v=cut(A);
        for(const js of [positive,negative]){
          const i=lowerBound(js,u),j=lowerBound(js,v),whole=i-lowerBound(js,a);let old=0;
          for(let k=j-1;k>=i;k--){const next=Math.floor((Math.floor(w/js[k])+1)/2)-A; save(A,S,p,old,next);old=next;}
          if(whole)save(A,S,p,old,S);
        }
      }
    }
  }
  return {segments,primeRows,groups};
}
const window=Number(process.argv[2] ?? 3);
if (![1,3].includes(window)) throw Error("Expected first or third E4 window");
const name="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H"+window+".lean";
const source=readFileSync(new URL("../stock/"+name,import.meta.url),"utf8");
const pattern=new RegExp("private theorem delta(\\d+) : W844MiddleSlice4_"+window+"\\.W844Large4\\.runL (\\d+) (\\d+) (\\d+) = \\((-?\\d+) : ℤ\\)","g");
const rows=[...source.matchAll(pattern)].map(m=>m.slice(1,4).map(Number));
if(rows.length!==30)throw Error("Expected each registered checkpoint");
console.log(JSON.stringify(queryProfile(prepare(4),rows),null,2));
