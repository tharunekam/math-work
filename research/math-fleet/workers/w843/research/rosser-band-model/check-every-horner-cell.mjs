import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
function compareEveryCell(hash) {
  const level = 1229, unit = 2 ** 25, count = 2 * (level + 1);
  let direct = new Float64Array(count);
  let even = Array(level + 1).fill(0n), odd = Array(level + 1).fill(0n);
  const phases = [], stateModules = [];
  const ends = new Set();
  for (let j = 3; j <= 511;) {
    const width = j < 16 ? 1 : j < 64 ? 4 : 8;
    ends.add(Math.min(511,j+width-1)); j += width;
  }
  let cells = 0, ceilings = 0, maxDividend = 0;
  function rounded(n,d) {
    if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||d<=0)throw Error("nonintegral input");
    const floor = Math.floor(n/d), a = floor*d, b=(floor+1)*d;
    if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b)||a>n||b<=n)throw Error("division diagnostic");
    maxDividend=Math.max(maxDividend,n); ceilings++;
    return floor + Number(a!==n);
  }
  const up=(n,d)=>(n+d-1n)/d;
  for (let band = 3; band <= 511; band++) {
    const charge=band+1, den=125*band, denominator=BigInt(den);
    const check=new Float64Array(count), next=[[],[]];
    for (let cost=0; cost<=level; cost++) {
      for (let parity=0; parity<2; parity++) {
        const successors=[];
        for(let k=0;;k++){
          const nextCost=cost+charge*k, by=(parity+k)%2;
          if(k>0 && by===0 && 5*nextCost+12*charge>5*level)break;
          successors.push(direct[Math.min(nextCost,level)*2+by]);
        }
        let a=unit;
        for(let k=successors.length;k>0;k--)a=successors[k-1]+rounded(139*a,den*k);
        a=rounded(a*den,den-139);
        const first0=Math.floor(Math.max(0,5*level-(12*charge+5*cost))/(5*charge))+1;
        const first=first0+(parity+first0)%2;
        if(first!==successors.length)throw Error("first discarded rank");
        let b=BigInt(unit);
        for(let k=first-1;k>=0;k--){
          const row=(parity+k)%2===0?even:odd;
          b=row[Math.min(level,cost+k*charge)]+up(139n*b,denominator*BigInt(k+1));
        }
        b=up(b*denominator,denominator-139n);
        if(BigInt(a)!==b)throw Error("different cells "+[band,cost,parity].join(","));
        check[2*cost+parity]=a; next[parity].push(b); cells++;
      }
    }
    direct=check; [even,odd]=next;
    const row=Array.from(check).join(",");
    phases.push({band,sha256:hash(row,"sha256")});
    if(ends.has(band)){
      const k=stateModules.length, name="HornerState"+String(k).padStart(3,"0");
      const source="import HornerSegments\nnamespace Fleet687.Rosser.Horner\ndef vec"+k+" : Array Nat := #["+row+"]\nend Fleet687.Rosser.Horner\n";
      stateModules.push({module:name,ending_band:band,bytes:source.length,sha256:hash(source,"sha256"),git_blob:hash("blob "+source.length+"\0"+source,"sha1")});
    }
  }
  const margin=32*(unit-direct[0])-(unit+direct[1]);
  if(cells!==1252140||ceilings!==8127698||stateModules.length!==81||direct[0]!==30358820||direct[1]!==25214538||margin!==43490614)throw Error("incorrect full output");
  return {level,unit,cells,ceilings,maximum_safe_dividend:maxDividend,roots:[direct[0],direct[1]],scaled_mixed_margin:margin,rows:phases,generated_lean_states:stateModules};
}
const hash=(data,algorithm)=>createHash(algorithm).update(data).digest("hex");
const result=compareEveryCell(hash);
const original=JSON.parse(readFileSync(new URL("./all-horner-rows.json",import.meta.url),"utf-8"));
if(JSON.stringify(result)!==JSON.stringify(original))throw Error("row or Lean source identity mismatch");
console.log(JSON.stringify({cells:result.cells,ceilings:result.ceilings,roots:result.roots,rows:result.rows.length,lean_states:result.generated_lean_states.length,margin:result.scaled_mixed_margin}));
