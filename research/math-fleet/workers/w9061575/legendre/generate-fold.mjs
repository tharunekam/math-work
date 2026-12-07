import {readFileSync} from "node:fs";

function foldSource(source){
  let removed=0, ranks=0, predicates=0;
  const stripped=source.replace("import RankPacket","import FoldRank")
    .replace("ShortPi RankPacket","ShortPi FoldRank")
    .replace(/^private def d(\d+) \(j : ℕ\) : ℕ :=\n  \(0x[0-9a-f]+ >>> \(39\*j\)\) % 549755813888\n/gm,()=>{removed++;return "";})
    .replace(/(private abbrev p\d+ := )Packet inclusive d(\d+) (\d+)/g,(_,p,d,x)=>{
      if(d!==x)throw Error("data and root mismatch");predicates++;return p+"Packet "+x;
    })
    .replace(/(^  ranked )d(\d+) (\d+) (\d+) /gm,(_,p,d,a,x)=>{
      if(d!==x)throw Error("rank and root mismatch");ranks++;return p+a+" "+x+" ";
    });
  if(removed!==47 || ranks!==47 || predicates!==47 || stripped.includes("39*j"))
    throw Error("incomplete stack removal");
  return stripped;
}

const args=process.argv.slice(2);
if(args.length>1 || (args.length===1 && args[0]!=="--norm-num"))throw Error("usage: node generate-fold.mjs [--norm-num]");
const name=args[0]==="--norm-num"?"SolutionPacket":"SolutionPacketGcd";
process.stdout.write(foldSource(readFileSync(new URL("./"+name+".lean",import.meta.url),"utf8")));
