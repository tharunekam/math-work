import {readFileSync,writeFileSync} from "node:fs";

function serializeTables(source) {
  const plan=[
    ["CoarseData","coarseOK",97,3125],
    ["ShortPi","agrees",31,4096],
    ["WheelData","fastWheelOK",49,2310],
    ["RankCutoffs","rankOK",39,1868],
    ["CommonPrimeTest","dividesAt",29,1868],
  ];
  const summary=[];
  for(const [module,predicate,expected,total] of plan) {
    const opener="section From"+module+"\n",closer="\nend From"+module;
    const begin=source.indexOf(opener),end=source.indexOf(closer,begin+opener.length);
    if(begin<0||end<0)throw Error("missing assembled module "+module);
    const block=source.slice(begin+opener.length,end);
    const atom=new RegExp("(?:(?:^set_option (?:maxHeartbeats|maxRecDepth|synthInstance.maxHeartbeats|synthInstance.maxSize) \\d+ in\\n)*)^private theorem ([\\w']+) : (allOK "+predicate+
      " \\d+ \\d+ = true) :=(?: (by decide \\+kernel)|\\n  (joinOK [^\\n]+))","gm");
    const matches=[...block.matchAll(atom)];
    if(matches.length!==expected)throw Error("changed finite table "+module+": "+matches.length);
    const rest=block.replace(atom,"");
    const seen=new Set(), options=new Set();
    for(const m of matches) {
      for(const o of m[0].matchAll(/^set_option .+ in$/gm))options.add(o[0]);
      if(m[4]) {
        const names=m[4].split(/\s+/).slice(4);
        if(names.length!==2||names.some(k=>!seen.has(k)))throw Error("nonlocal join in "+module+": "+m[4]);
      }
      seen.add(m[1]);
    }
    const last=matches.at(-1);
    if(last[2]!=="allOK "+predicate+" "+total+" 0 = true" || !last[4])throw Error("changed complete table "+module);
    for(const m of matches.slice(0,-1)){
      if(new RegExp("\\b"+m[1]+"\\b").test(rest))throw Error("externally used intermediate "+m[1]);
    }
    const input = matches.map(m=>m[3]??m[4]);
    if(![...options].some(o=>o.startsWith("set_option maxHeartbeats ")))options.add("set_option maxHeartbeats 0 in");
    const lines=[...options,"private theorem "+last[1]+" : "+last[2]+" := by"];
    for(const m of matches.slice(0,-1))lines.push("  have "+m[1]+" : "+m[2]+" := "+(m[3]??m[4]));
    lines.push("  exact "+last[4]);
    const replacement=lines.join("\n"),first=matches[0],after=last.index+last[0].length;
    const between=block.slice(first.index,after).replace(atom,"").trim();
    if(between!=="")throw Error("finite table is interleaved with other declarations");
    const changed=block.slice(0,first.index)+replacement+block.slice(after);
    source=source.slice(0,begin+opener.length)+changed+source.slice(end);
    summary.push({module,predicate,former_top_level_declarations:matches.length,
      closed_kernel_checks:input.filter(s=>s==="by decide +kernel").length,top_level_declarations:1});
  }
  return {source,summary};
}

const [input,output]=process.argv.slice(2);
if(!input||!output||input===output)throw Error("usage: node serialize-prelude.mjs INPUT.lean DISTINCT_OUTPUT.lean");
const {source,summary}=serializeTables(readFileSync(input,"utf8"));
if(Buffer.byteLength(source)>512*1024)throw Error("canonical byte limit exceeded");
writeFileSync(output,source);
console.log(JSON.stringify(summary,null,2));
