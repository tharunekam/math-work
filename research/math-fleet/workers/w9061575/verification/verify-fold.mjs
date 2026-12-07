import {readFileSync} from "node:fs";
import {divisorCover} from "../legendre/divisor-cover.mjs";
import * as arithmetic from "./fixed-machine-reference.mjs";
function auditFold(source,rows,api) {
  const roots=new Map(), packets=new Map();
  for(const m of source.matchAll(/^private abbrev (p\d+) := Packet (\d+)$/gm)) roots.set(m[1],Number(m[2]));
  for(const m of source.matchAll(/^private theorem h\d+_\d+ : (p\d+) (\d+) (\d+) (\d+) := tested/gm)){
    const x=roots.get(m[1]);if(x===undefined)throw Error("unbound root");
    if(!packets.has(x))packets.set(x,[]);
    packets.get(x).push(m.slice(2).map(Number));
  }
  const required=new Map(rows.flatMap(r=>[[r.p,r.n*r.i],[r.q,r.n*r.j],[r.s,r.n*r.k]]));
  const limits=[0,0,0,0], calls=[0,0,0,0];let intervals=0,terminals=0;
  function evaluate(depth,index,x) {
    calls[depth]++;
    const direct=api.terminalValue(x,index);
    if(direct!==undefined){terminals++;return direct;}
    limits[depth]++;
    if(!depth)throw Error("insufficient descent at x="+x+" cutoff="+index);
    let loss=0;
    for(let j=0;j<index;j++)loss+=evaluate(depth-1,j,Math.floor(x/api.cutoff(j+1)));
    return api.terminalValue(x,0)-loss;
  }
  let checked=0;
  for(const m of source.matchAll(/^  ranked (\d+) (\d+) (\d+) (\d+) /gm)) {
    const [a,x,rank,total]=m.slice(1).map(Number);
    let expectedCutoff=0;while(api.cutoff(expectedCutoff+1)**2<=x)expectedCutoff++;
    if(a!==expectedCutoff||rank!==required.get(x))throw Error("wrong root "+x);
    let start=0,loss=0;
    for(const [s,n,expected] of packets.get(x)){
      if(s!==start||n<=0)throw Error("invalid partition");
      let value=0;
      for(let j=s;j<s+n;j++)value+=evaluate(3,j,Math.floor(x/api.cutoff(j+1)));
      if(value!==expected)throw Error("interval sum mismatch: "+x+","+s);
      loss+=value;start+=n;intervals++;
    }
    if(start!==a||loss!==total||api.terminalValue(x,0)-loss+a+4!==rank)throw Error("wrong total");
    checked++;
  }
  if(checked!==47||roots.size!==checked||packets.size!==checked||rows.length!==86)throw Error("coverage incomplete");
  return {witnesses:rows.length,ranks:required.size,large_ranks:checked,intervals,
    calls_by_remaining_depth:calls,nonterminals_by_remaining_depth:limits,terminal_values:terminals,
    signed_stack_transitions:0,status:"PASS"};
}

const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const input=process.argv[2]??"SolutionFold";
if(!["SolutionFold","SolutionFoldBounded"].includes(input))throw Error("unknown fold source");
console.log(JSON.stringify(auditFold(read("../legendre/"+input+".lean"),divisorCover(JSON.parse(read("../search/witnesses.json"))),arithmetic),null,2));
