import {readFileSync} from "node:fs";
import * as arithmetic from "./fixed-machine-reference.mjs";
import {divisorCover} from "../legendre/divisor-cover.mjs";
function verifyFields(source,reference,rows,api) {
  const map=new Map();
  for(const m of source.matchAll(/^private def v(\d+) \(j : ℕ\) : ℕ := \(0x([a-f0-9]+) >>> \(21\*j\)\)%2097152\nprivate abbrev p(\d+) := Packet (\d+)/gm)){
    if(m[1]!==m[3])throw Error("field/predicate key mismatch");
    map.set(Number(m[4]),{id:m[1],data:BigInt("0x"+m[2])});
  }
  const rankData=new Map(rows.flatMap(w=>[[w.p,w.n*w.i],[w.q,w.n*w.j],[w.s,w.n*w.k]]));
  let heavy=0,terminal=0,packets=0,maxChecks=0,fieldsHex=0;
  function value(d,j,x) {
    const c=api.terminalValue(x,j);
    if(c!==undefined)return [c,1];
    if(!d)throw Error("insufficient recursion depth");
    let loss=0,work=0;
    for(let k=0;k<j;k++){
      const [v,w]=value(d-1,k,Math.floor(x/api.cutoff(k+1)));loss+=v;work+=w;
    }
    return [api.terminalValue(x,0)-loss,work];
  }
  for(const [x,{id,data}] of map) {
    const ref=reference.find(t=>t.x===x),fields=new Set(ref.cells.map(t=>t[0]));
    let a=0;while(api.cutoff(a+1)**2<=x)a++;
    const results=[], rank=rankData.get(x);
    fieldsHex+=data.toString(16).length;
    for(let j=0;j<a;j++) {
      const y=Math.floor(x/api.cutoff(j+1)),t=api.terminalValue(y,j);
      const raw=Number((data>>BigInt(21*j))&((1n<<21n)-1n));
      if(t===undefined){
        const [v,w]=value(3,j,y);
        if(raw!==v||!fields.has(j))throw Error("incorrect transported phi result");
        heavy++;maxChecks=Math.max(maxChecks,w);results.push(raw);
      }else {
        if(raw!==0||fields.has(j))throw Error("unneeded transported phi result");
        terminal++;results.push(t);
      }
    }
    if(data>>BigInt(21*a))throw Error("unused trailing packet");
    const part=source.slice(source.indexOf("private abbrev p"+id+" :="),source.indexOf("private theorem ranked_"+x+" :"));
    const blocks=[...part.matchAll(/^private theorem (h\d+_\d+) : p\d+ 0 (\d+) (\d+) := (.*?) \(by decide \+kernel\)$/gm)];
    let consumed=0,total=0,prev=null;
    for(const b of blocks) {
      const end=Number(b[2]),v=results.slice(consumed,end).reduce((sum,w)=>sum+w,0);
      const expr=prev?"extend v"+id+" "+(end-consumed)+" "+v+" "+prev:"tested v"+id;
      total+=v;if(end<=consumed||total!==Number(b[3])||expr!==b[4])throw Error("invalid cumulative field proof");
      consumed=end;prev=b[1];packets++;
    }
    if(consumed!==a||api.terminalValue(x,0)-total+a+4!==rank)throw Error("final prime rank mismatch");
  }
  if(map.size!==47||heavy!==3163||packets!==469)throw Error("unexpected source coverage");
  return {canonical_witnesses:rows.length,distinct_ranks:rankData.size,large_ranks:map.size,
    checked_fields:heavy,computed_immediate_values:terminal,cumulative_packets:packets,
    field_width:21,total_hexadecimal_digits:fieldsHex,maximum_scalar_leaves_per_field:maxChecks,
    signed_stack_steps:0,status:"PASS"};
}
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const rows=divisorCover(JSON.parse(read("../search/witnesses.json")));
console.log(JSON.stringify(verifyFields(read("../legendre/SolutionFields.lean"),
  JSON.parse(read("fixed-child-counts.json")),rows,arithmetic),null,2));
