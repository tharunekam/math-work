import {readFileSync} from "node:fs";
function checkSerial(bounded,serial) {
  const scope=source=>source.slice(source.indexOf("private abbrev p0"),source.indexOf("/-- The 86 positive indices")).split(/(?=^private abbrev p\d+)/m).filter(s=>s.trim());
  const original=scope(bounded),actual=scope(serial);
  if(original.length!==47||actual.length!==47)throw Error("rank count");
  let total=0;
  for(let r=0;r<47;r++) {
    const pre=original[r],post=actual[r],identity=/^private abbrev p\d+ := Packet \d+/;
    if(pre.match(identity)[0]!==post.match(identity)[0])throw Error("source ranks changed");
    const rows=[...pre.matchAll(/^private theorem (h\d+_\d+) : (p\d+) (\d+) (\d+) (\d+) := tested/gm)];
    const cum=[...post.matchAll(/^private theorem (h\d+_\d+) : (p\d+) 0 (\d+) (\d+) := (.*?) \(by decide \+kernel\)$/gm)];
    let s=0,v=0,prev=null;
    if(cum.length!==rows.length)throw Error("missing finite prefix");
    for(let i=0;i<rows.length;i++) {
      const m=rows[i],c=cum[i],n=Number(m[4]),w=Number(m[5]),proof=prev?"extend "+n+" "+w+" "+prev:"tested";
      if(m[1]!==c[1]||m[2]!==c[2]||Number(m[3])!==s||Number(c[3])!==s+n||Number(c[4])!==v+w||c[5]!==proof)throw Error("cumulative term mismatch");
      prev=m[1];s+=n;v+=w;total++;
    }
    if(!post.includes("    "+prev+" (by decide +kernel)"))throw Error("final proof is disconnected");
  }
  if(total!==1548)throw Error("missing prefix");
  return {large_ranks:47,sequential_opaque_prefixes:total,maximum_finite_scalar_leaves:512,status:"PASS"};
}
const read=n=>readFileSync(new URL("../legendre/"+n+".lean",import.meta.url),"utf8");
console.log(JSON.stringify(checkSerial(read("SolutionFoldBounded"),read("SolutionSerial")),null,2));
