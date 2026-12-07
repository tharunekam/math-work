import {readFileSync} from "node:fs";
import {divisorCover} from "../legendre/divisor-cover.mjs";
import * as machine from "./fixed-machine-reference.mjs";

function verifyPackets(source, rows, api) {
  const tables=new Map(),predicates=new Map(),packets=new Map(),finals=new Map();
  for(const m of source.matchAll(/^private def d(\d+) \(j : ℕ\) : ℕ :=\n  \(0x([a-f0-9]+) >>>/gm))
    tables.set(Number(m[1]),BigInt("0x"+m[2]));
  for(const m of source.matchAll(/^private abbrev (p\d+) := Packet inclusive d(\d+) (\d+)$/gm)) {
    if(m[2]!==m[3])throw Error("misbound packet data");
    predicates.set(m[1],Number(m[2]));
  }
  for(const m of source.matchAll(/^private theorem h\d+_\d+ : (p\d+) (\d+) (\d+) (\d+) := tested/gm)) {
    const x=predicates.get(m[1]);
    if(x===undefined)throw Error("unbound packet");
    if(!packets.has(x))packets.set(x,[]);
    packets.get(x).push(m.slice(2).map(Number));
  }
  for(const m of source.matchAll(/^  ranked d(\d+) (\d+) (\d+) (\d+) (\d+) /gm)) {
    const [x,a,repeated,rank,total]=m.slice(1).map(Number);
    if(x!==repeated || finals.has(x))throw Error("misbound final rank");
    finals.set(x,{a,rank,total});
  }
  const ranks=new Map(rows.flatMap(w=>[[w.p,w.n*w.i],[w.q,w.n*w.j],[w.s,w.n*w.k]]));
  const high=[...ranks].filter(([x])=>x>=200000);
  for(const m of [tables,predicates,packets,finals])if(m.size!==high.length)throw Error("incomplete rank sources");
  let transitions=0,heavy=0,implicit=0,intervalCount=0,maxWidth=0,maxWork=0;
  for(const [x,rank] of high) {
    const data=tables.get(x),fin=finals.get(x);
    if(fin?.rank!==rank)throw Error("unbound rank "+x);
    let a=0;while(api.cutoff(a+1)**2<=x)a++;
    if(fin.a!==a)throw Error("wrong square-root threshold");
    let start=0,loss=0;
    for(const [lo,n,v] of packets.get(x)) {
      if(lo!==start||n<=0||lo+n>a)throw Error("overlap or gap at "+x);
      let observed=0,totalWork=0;
      for(let j=lo;j<lo+n;j++) {
        const f=(data>>BigInt(39*j))&((1n<<39n)-1n);
        const y=Math.floor(x/api.cutoff(j+1)),term=api.terminalValue(y,j);
        if(term!==undefined) {
          if(f!==0n)throw Error("unused physical field");
          observed+=term;implicit++;totalWork++;
          continue;
        }
        const steps=Number(f>>29n),value=Number(f&((1n<<29n)-1n)),run=api.machineReference(y,j,steps);
        if(run.steps!==steps||run.word!==String(value))throw Error("rejected machine field");
        observed+=value;totalWork+=steps;transitions+=steps;heavy++;
      }
      if(observed!==v||n>128||totalWork>2048)throw Error("invalid sum or evaluation budget at "+x);
      start+=n;loss+=v;maxWidth=Math.max(maxWidth,n);maxWork=Math.max(maxWork,totalWork);intervalCount++;
    }
    if(start!==a||fin.total!==loss||api.terminalValue(x,0)-loss+a+4!==rank)throw Error("incorrect total "+x);
    if(data>>BigInt(39*a))throw Error("out-of-range physical data");
  }
  if(high.length!==47||intervalCount!==469||rows.length!==86)throw Error("unexpected coverage");
  return {canonical_witnesses:rows.length,distinct_prime_ranks:ranks.size,large_ranks:high.length,
    checked_intervals:intervalCount,heavy_children:heavy,terminal_children:implicit,vm_steps:transitions,
    maximum_interval_width:maxWidth,maximum_interval_work:maxWork,status:"PASS"};
}

const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const rows=divisorCover(JSON.parse(read("../search/witnesses.json")));
const checked=["SolutionPacket","SolutionPacketGcd"].map(n=>verifyPackets(read("../legendre/"+n+".lean"),rows,machine));
if(JSON.stringify(checked[0])!==JSON.stringify(checked[1]))throw Error("differing proof packets");
console.log(JSON.stringify(checked[0],null,2));
