import {readFileSync} from "node:fs";
import * as machine from "../verification/fixed-machine-reference.mjs";
import {divisorCover} from "./divisor-cover.mjs";

function renderPackets(source, rows, api, {gcd=false, width=128, budget=2048}={}) {
  const at=source.indexOf("/-- The 86 positive indices");
  if(at<0) throw Error("missing canonical conclusion");
  const tail=source.slice(at);
  const parts=source.slice(0,at).split(/(?=^private def d\d+ \(j : ℕ\) : ℕ :=)/m);
  let head=parts.shift().replace("import ShortRank",gcd?"import RankPacket\nimport CommonPrimeTest":"import RankPacket");
  head=head.replace("open OMA.S_oeis_a257926 ShortPi","open OMA.S_oeis_a257926 ShortPi RankPacket"+(gcd?" CommonPrimeTest":""));
  head=head.replace("set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n","");
  const optionLines=["set_option maxRecDepth 32768 in","set_option maxHeartbeats 0 in"];
  const output=[head.trimEnd(),""], ranks=new Map(rows.flatMap(w=>[[w.p,w.n*w.i],[w.q,w.n*w.j],[w.s,w.n*w.k]]));
  const intervals=[];
  for(const part of parts){
    const found=/^(private def d(\d+) \(j : ℕ\) : ℕ :=\n  \(0x([a-z0-9]+) >>> \(39\*j\)\) % 549755813888)\n/.exec(part);
    if(!found) throw Error("unrecognized packed-cell declaration");
    const rowId=intervals.length, pred="p"+rowId;
    const x=Number(found[2]), rank=ranks.get(x), bits=BigInt("0x"+found[3]), name="d"+x;
    let a=0;while(api.cutoff(a+1)**2<=x)a++;
    output.push(found[1], "private abbrev "+pred+" := Packet inclusive "+name+" "+x, "");
    const parts=[],intervalsHere=[];
    let start=0,cost=0,loss=0,total=0;
    function push(end){
      const n=end-start,h="h"+rowId+"_"+parts.length;
      output.push(...optionLines,"private theorem "+h+" : "+pred+" "+start+" "+n+" "+loss+" := tested (by decide +kernel)");
      parts.push(h);intervalsHere.push([start,n,loss,cost]);start=end;cost=0;loss=0;
    }
    for(let j=0;j<a;j++) {
      const y=Math.floor(x/api.cutoff(j+1));
      const term=api.terminalValue(y,j);
      const field=(bits >> BigInt(39*j)) & ((1n<<39n)-1n);
      const run=Number(field>>29n);
      const val=term===undefined ? Number(field & ((1n<<29n)-1n)) : term;
      if(term!==undefined && field!==0n)throw Error("noncanonical terminal data");
      const work=run||1;
      if(j>start && (j-start>=width || cost+work>budget))push(j);
      cost+=work;loss+=val;total+=val;
    }
    if(start<a)push(a);
    if(api.terminalValue(x,0)-total+a+4!==rank)throw Error("bad full loss at "+x);
    const joined=(ps)=>{if(ps.length===1)return ps[0];let mid=ps.length>>1;return "(combine "+joined(ps.slice(0,mid))+" "+joined(ps.slice(mid))+")";};
    const prime=gcd?"(certify "+x+" (by decide +kernel))":"(by norm_num1)";
    output.push("", ...optionLines,"private theorem ranked_"+x+" : prime "+rank+" = "+x+" :=",
      "  ranked "+name+" "+a+" "+x+" "+rank+" "+total+" "+prime+" (by decide +kernel)",
      "    "+joined(parts)+" (by decide +kernel)", "");
    intervals.push({x,rank,a,total,intervals:intervalsHere});
  }
  output.push(tail);
  return {source:output.join("\n"),intervals};
}

const args=process.argv.slice(2);
const options={gcd:false,width:128,budget:2048};
let intervals=false;
for(let i=0;i<args.length;i++) {
  const key=args[i];
  if(key==="--gcd")options.gcd=true;
  else if(key==="--intervals")intervals=true;
  else if(key==="--width" || key==="--budget") {
    const value=Number(args[++i]);
    if(!Number.isSafeInteger(value)||value<=0)throw Error(key+" needs a positive integer");
    options[key.slice(2)]=value;
  } else throw Error("usage: node generate-packets.mjs [--gcd] [--intervals] [--width N] [--budget N]");
}
const read=n=>readFileSync(new URL(n,import.meta.url),"utf8");
const rows=divisorCover(JSON.parse(read("../search/witnesses.json")));
const result=renderPackets(read("SolutionCover.lean"),rows,machine,options);
process.stdout.write(intervals?JSON.stringify(result.intervals,null,2)+"\n":result.source);
