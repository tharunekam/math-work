import { readFileSync } from "node:fs";

function serialOrder199(table) {
  const k=199, full=10n**199n-1n;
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
      const F=d+10n,C=d-a,L=(198-j+199)%199||199;
      if(10n*C>=d||100n*C<d)continue;
      windows++;if((10n*C*10n**BigInt(L)+1n)%d)throw Error("wrong residue");
      for(const blocks of parse(String(C),0,F,1n,[]))seen.push({F:String(F),C:String(C),L,blocks});
    }
  }
  return {period:k,total_listed_divisors:ds.length,exact_order_denominators:order,width_matched_residues:windows,parsed:seen};
}

const table = JSON.parse(readFileSync(new URL("./order199-factors.json", import.meta.url))).factors;
console.log(JSON.stringify(serialOrder199(table),null,2));
