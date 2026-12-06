"use strict";
function rechunk(source, sizes) {
  const names = {
    p: ["checkPacket", "packets_ok", 93],
    o: ["checkOffset", "offsets_ok", 1480],
    t: ["checkTiny", "tiny_ok", 3840]
  };
  let result = source;
  const intervals = {};
  for (const [tag, bound] of Object.entries(sizes)) {
    if (!Object.hasOwn(names, tag) || !Number.isSafeInteger(bound) || bound < 1)
      throw Error("Invalid wheel certificate block size");
    const [test, theorem, total] = names[tag];
    const begin = result.indexOf("private def "+tag+"0 : PLift (good "+test+" ");
    const top = result.indexOf("private theorem "+theorem+" : good "+test+" 0 "+total+" :=",begin);
    const end = result.indexOf("\n",top);
    if (begin<0 || top<begin || end<0) throw Error("Missing original exact " + test + " certificate");
    const lines=[];
    intervals[tag]=[];
    function node(lo,n){
      if(n<=bound){
        intervals[tag].push([lo,n]);
        lines.push("private def "+tag+lo+" : PLift (good "+test+" "+lo+" "+n+") := ⟨by unfold good; decide +kernel⟩");
        return tag+lo+".down";
      }
      const left=Math.floor(n/2),right=n-left;
      const a=node(lo,left),b=node(lo+left,right);
      return "(join_good "+test+" "+lo+" "+left+" "+right+" "+a+" "+b+")";
    }
    const tree=node(0,total);
    if (intervals[tag].reduce((a,[x,n])=>{if(x!==a)throw Error("Gap");return a+n},0)!==total)
      throw Error("Wrong final endpoint");
    lines.push("private theorem "+theorem+" : good "+test+" 0 "+total+" := "+tree);
    result=result.slice(0,begin)+lines.join("\n")+result.slice(end);
  }
  return {source:result,intervals};
}
module.exports={rechunk};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
  const src=fs.readFileSync(path.join(__dirname,"../SmallWheel.lean"),"utf8");
  if(crypto.createHash("sha256").update(src).digest("hex")!=="ebfcb796ab763684e57c12dfda9acd3ffb79155ec769d0734625d20c4b6be812")
    throw Error("Original wheel source changed");
  const out=rechunk(src,{p:6,o:94,t:480});
  if(out.source!==fs.readFileSync(path.join(__dirname,"SmallWheel.lean"),"utf8"))throw Error("Rebuilt wheel differs");
  console.log(JSON.stringify(out.intervals));
}
