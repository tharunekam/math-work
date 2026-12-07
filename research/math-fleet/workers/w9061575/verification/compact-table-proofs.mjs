import {readFileSync,writeFileSync} from "node:fs";
import {resolve} from "node:path";

function compactTableProofs(source) {
  const plans=[["CoarseData","coarseOK",3125],["ShortPi","agrees",4096],["WheelData","fastWheelOK",2310],["RankCutoffs","rankOK",1868],["CommonPrimeTest","dividesAt",1868]];
  const summary=[];
  for(const [mod,fn,total] of plans) {
    const head="section From"+mod+"\n",tail="\nend From"+mod;
    const a=source.indexOf(head),b=source.indexOf(tail,a+head.length);
    if(a<0||b<0)throw Error("Missing table "+mod);
    const body=source.slice(a+head.length,b);
    if(mod==="CoarseData" && body.includes("private theorem allEdges : allOK edgeOK 25000 0 = true"))continue;
    const match=body.match(new RegExp("(^private theorem (\\w+) : allOK "+fn+" "+total+" 0 = true := by\\n)((?:  have [^\\n]+\\n)+)  exact (joinOK[^\\n]+)","m"));
    if(!match)throw Error("Unknown proof form in "+mod);
    const nodes=new Map();
    for(const line of match[3].trimEnd().split("\n")) {
      const m=line.match(new RegExp("^  have (\\w+) : allOK "+fn+" (\\d+) (\\d+) = true := (.+)$"));
      if(!m||nodes.has(m[1]))throw Error("Unrecognized node "+line);
      nodes.set(m[1],{width:Number(m[2]),start:Number(m[3]),proof:m[4]});
    }
    nodes.set(match[2],{width:total,start:0,proof:match[4]});
    const seen=new Set(),leaves=[];
    function build(name,start,width,indent) {
      const n=nodes.get(name);
      if(!n||n.width!==width||n.start!==start||seen.has(name))throw Error("Inconsistent range "+name);
      seen.add(name);
      if(n.proof==="by decide +kernel") {
        leaves.push([start,width]);
        return indent+"(by decide +kernel)";
      }
      const m=n.proof.match(/^joinOK (\d+) (\d+) (\d+) (\w+) (\w+)$/);
      if(!m || Number(m[3])!==start || Number(m[1])+Number(m[2])!==width)throw Error("Bad join "+name);
      return indent+"(joinOK (f := "+fn+") "+m[1]+" "+m[2]+" "+m[3]+"\n"+
        build(m[4],start,Number(m[1]),indent+"  ")+"\n"+build(m[5],start+Number(m[1]),Number(m[2]),indent+"  ")+")";
    }
    const compact=match[1]+"  exact\n"+build(match[2],0,total,"    ");
    if(seen.size!==nodes.size || leaves.reduce((n,v)=>n+v[1],0)!==total)throw Error("Incomplete certificate "+mod);
    source=source.slice(0,a+head.length)+body.replace(match[0],compact)+source.slice(b);
    summary.push({module:mod,positions:total,kernelChecks:leaves.length,eliminatedLocalNames:seen.size-1,oldCharacters:match[0].length,newCharacters:compact.length});
  }
  return {source,summary};
}

const [input,output]=process.argv.slice(2);
if (!input || !output || resolve(input)===resolve(output)) throw Error("Usage: node compact-table-proofs.mjs INPUT.lean DISTINCT_OUTPUT.lean");
const result=compactTableProofs(readFileSync(input,"utf8"));
writeFileSync(output,result.source);
console.log(JSON.stringify(result.summary));
