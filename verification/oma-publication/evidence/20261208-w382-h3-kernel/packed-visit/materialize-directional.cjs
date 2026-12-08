const fs = require("node:fs");
const path = require("node:path");
const foundation = fs.readFileSync(path.join(__dirname,"DirectionalAvailability.leanfrag"),"utf8");

function useDirectionalAvailability(source) {
  const marker="end Erdos142Interval90.ImplicitTwelve";
  if (!source.includes(marker)) throw Error("unrecognized availability foundation");
  const leftStart=source.indexOf("def visit (p : Pool)"), leftEnd=source.indexOf("end Erdos142Interval90.PackedLeft",leftStart);
  if(leftStart<0 || leftEnd<0) throw Error("unrecognized descending traversal");
  const left=source.slice(leftStart,leftEnd);
  if(!left.includes("let board := ImplicitTwelve.permitted front") || !left.includes("ImplicitTwelve.supported free held")) throw Error("original prefix availability changed");
  const revised=left.replaceAll("ImplicitTwelve.permitted front","DirectionalAvailability.allowed true 7 front")
      .replaceAll("ImplicitTwelve.supported free held","DirectionalAvailability.supports free held true 7");
  source=source.slice(0,leftStart)+revised+source.slice(leftEnd);
  const right="check cap 45 word (permitted word) (fromWord word 45)";
  const sound="checked oracle free 45 word (permitted word) (fromWord word 45) held\n    (ImplicitTwelve.supported free held)";
  for(const key of [right,sound]) if(source.split(key).length!==2) throw Error("unexpected original right initialization");
  return source.replace(marker,marker+"\n\n"+foundation)
      .replace(right,"check cap 45 word (DirectionalAvailability.allowed false 22 word) (fromWord word 45)")
      .replace(sound,"checked oracle free 45 word (DirectionalAvailability.allowed false 22 word) (fromWord word 45) held\n    (DirectionalAvailability.supports free held false 22)");
}

if(require.main===module) {
  const [input,output] = process.argv.slice(2);
  if(!input || !output) throw Error("Usage: node materialize-directional.cjs original.lean optimized.lean");
  fs.writeFileSync(output,useDirectionalAvailability(fs.readFileSync(input,"utf8")));
}
module.exports={useDirectionalAvailability};
