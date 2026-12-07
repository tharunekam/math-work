import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { revolutionShard } from "../../inverse_period_rotation.mjs";
import core from "../../inverse_period_relaxed.mjs";

function serialPrimePeriod(k,table) {
  if(!Number.isSafeInteger(k)||k<=1)throw Error('bad period');
  for(let p=2;p*p<=k;p++)if(k%p===0)throw Error('not a prime period');
  const full=10n**BigInt(k)-1n;
  let ds=[1n], rebuilt=1n;
  for(const [key,e] of Object.entries(table)){
    const p=BigInt(key),prev=ds, next=[];
    for(let v=0,t=1n;v<=e;v++,t*=p)for(const d of prev)next.push(d*t);
    ds=next;rebuilt*=p**BigInt(e);
  }
  if(rebuilt!==full||new Set(ds).size!==ds.length)throw Error("noncanonical factors");
  const seen=[];
  function parse(s,at,left,last,blocks){
    if(at===s.length)return left===1n ? [blocks]:[];
    if(s[at]==="0")return [];
    const out=[];
    for(let j=at+1;j<s.length;j++){
      const p=BigInt(s.slice(at,j));if(p>left)break;
      if(p<=last||left%p!==0n||s[j]==="0")continue;
      for(let u=j+1;u<=s.length;u++){
        const e=Number(s.slice(j,u));if(e>left.toString(2).length)break;
        const v=p**BigInt(e);if(v>left)break;
        if(left%v===0n)out.push(...parse(s,u,left/v,p,[...blocks,[String(p),e]]));
      }
    }
    return out;
  }
  let order=0,windows=0;
  for(const d of ds){if(9n%d===0n)continue;order++;
    let a=1n;for(let j=0;j<k;j++,a=a*10n%d){
      const F=d+10n,C=d-a,L=(k-1-j+k)%k||k;
      if(10n*C>=d||100n*C<d)continue;
      windows++;if((10n*C*10n**BigInt(L)+1n)%d)throw Error("wrong residue");
      for(const blocks of parse(String(C),0,F,1n,[]))seen.push({F:String(F),C:String(C),L,blocks});
    }
  }
  return {period:k,total_listed_divisors:ds.length,exact_order_denominators:order,width_matched_residues:windows,parsed:seen};
}

const packet = JSON.parse(readFileSync(new URL("./table.json", import.meta.url)));
for (const known of packet.periods) {
  const k=known.period, factors=packet.factorizations[k];
  const exact=serialPrimePeriod(k,factors);
  assert.deepEqual(exact,known);
  const entries=Object.entries(factors).map(([p,e])=>[BigInt(p),e]);
  const [left]=core.splitDivisors(entries);
  const rotated=revolutionShard(k,factors,0,left.length,core);
  assert.equal(rotated.exact_denominators,known.exact_order_denominators);
  assert.equal(rotated.width_candidates,known.width_matched_residues);
  assert.deepEqual(rotated.relaxed_encodings,known.parsed.map(row=>[row.F,row.C,row.L,k,row.blocks]));
}
console.log(JSON.stringify(packet.summary,null,2));
