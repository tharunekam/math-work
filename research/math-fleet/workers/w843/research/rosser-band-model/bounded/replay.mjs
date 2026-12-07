import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
function perBandHorner(bindings, limits, hash) {
  const D = 1229, size = 2460, unit = 2n ** 25n;
  const up = (n, d) => (n + d - 1n) / d;
  let previous = Array(size).fill(0n), priorCap = 0n;
  let originalTerms=0, fullTerms=0, pairedTerms=0, collapsed=0, fallback=0;
  const bands=[];
  for (let j=3;j<=511;j++) {
    const width=limits[j-3], charge=j+1, den=BigInt(125*j);
    const fixedPoint=up((priorCap+1n)*den,den-139n);
    const cap=fixedPoint>unit?fixedPoint:unit;
    if(priorCap>cap||139n*cap>(cap-priorCap)*den||previous.some(v=>v>priorCap))throw Error("incorrect interval bound "+j);
    const afterCap=up(den*cap,den-139n),table=Array(size);
    let direct=0, agreed=0,terms=0;
    for(let i=0;i<size;i++){
      const s=Math.floor(i/2),parity=i%2;
      let rank=Math.max(1,Math.floor((5*D-12*charge-5*s)/(5*charge))+1); rank+=(parity+rank)%2;
      originalTerms+=rank;
      const update=(k,v)=>previous[2*Math.min(D,s+k*charge)+(parity+k)%2]+up(139n*v,den*BigInt(k+1));
      let value;
      if(rank<=2*width){
        value=unit;
        for(let k=rank-1;k>=0;k--)value=update(k,value);
        value=up(value*den,den-139n); direct++;fullTerms+=rank;terms+=rank;
      }else{
        let lower=1n,upper=cap;
        for(let k=width-1;k>=0;k--){lower=update(k,lower);upper=update(k,upper);}
        const lo=up(lower*den,den-139n),hi=up(upper*den,den-139n);
        pairedTerms+=width;terms+=2*width;
        if(lo===hi){
          value=lo;agreed++;collapsed++;
        }else{
          value=unit;
          for(let k=rank-1;k>=0;k--)value=update(k,value);
          value=up(value*den,den-139n);fallback++;fullTerms+=rank;terms+=rank;
        }
      }
      if(value>afterCap)throw Error("output above invariant");
      table[i]=value;
    }
    const sha=hash(table.join(","));
    if(bindings.rows[j-3].band!==j||sha!==bindings.rows[j-3].sha256)throw Error("different original table");
    bands.push({j,prior_cap:String(priorCap),tail_cap:String(cap),next_cap:String(afterCap),direct_cells:direct,collapsed_cells:agreed,actual_nested_quotients:terms,sha256:sha});
    previous=table;priorCap=afterCap;
  }
  return {widths:limits,full_states:size*509,original_nested:originalTerms,direct_nested:fullTerms,paired_prefix_length:pairedTerms,actual_nested:fullTerms+2*pairedTerms,collapsed_cells:collapsed,full_recurrence_fallbacks:fallback,roots:previous.slice(0,2).map(String),bands};
}
const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url),"utf8"));
const expected=read("./bounded-rows.json");
const observed=perBandHorner(read("../all-horner-rows.json"),expected.widths,raw=>createHash("sha256").update(raw).digest("hex"));
if(JSON.stringify(observed)!==JSON.stringify(expected))throw Error("bounded recurrence, source rows or operation counts differ");
console.log(JSON.stringify({rows:observed.bands.length,states:observed.full_states,original_nested:observed.original_nested,actual_nested:observed.actual_nested,collapsed:observed.collapsed_cells,roots:observed.roots}));
