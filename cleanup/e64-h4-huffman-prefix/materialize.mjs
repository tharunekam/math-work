import fs from 'node:fs';
import {createHash} from 'node:crypto';
function materialize(source) {
  function table(tree,width,cut) {
    let out=0n;
    for(let v=0;v<256;v++){
      let node=0, branch=0, used=0;
      for(let k=1;k<=8;k++){used=k; const bit=(v>>(8-k))&1;branch=Number((tree>>BigInt(width*(2*node+bit)))&((1n<<BigInt(width))-1n));if(branch<cut)break;node=branch-cut;}
      out|=BigInt(branch+512*used)<<BigInt(16*v);
    }
    return "0x"+out.toString(16);
  }
  function once(s,a,b){if(s.split(a).length!==2)throw Error("unexpected count "+a);return s.replace(a,b)}
  function many(s,a,b,n){if(s.split(a).length!==n+1)throw Error("unexpected count "+a);return s.split(a).join(b)}
  const marker="namespace W402.LongestPath.Fixed.P13\n";
  let [prefix,tail]=source.split(marker);if(!tail)throw Error("no certificates");
  prefix=once(prefix,"  commonRanks : Nat\n","  commonRanks : Nat\n  opPrefix : Nat\n  oldPrefix : Nat\n  mapPrefix : Nat\n  pathPrefix : Nat\n  keepPrefix : Nat\n");
  const extraSymbol=`/-- Decode an eight-bit prefix in one lookup. Entries encode the raw tree
    branch in the low nine bits and the number of consumed bits above it.
    If the prefix ends at an internal node, use the original decoder. -/
def Packet.fastSymbol (p : Packet) (tree table offset : Nat) : Nat × Nat :=
  let entry := digit 16 table (p.window offset 8)
  let branch := entry % 512
  let used := entry / 512
  if branch < 128 then (branch, offset + used)
  else p.symbol tree 24 (offset + used) (branch - 128)

`;
  prefix=once(prefix,"def Packet.natural (p : Packet) (tree offset : Nat)",extraSymbol+"def Packet.natural (p : Packet) (tree table offset : Nat)");
  prefix=once(prefix,"def Packet.field (p : Packet) (tree cutoff offset : Nat)","def Packet.field (p : Packet) (tree table cutoff offset : Nat)");
  prefix=many(prefix,"p.symbol tree 32 offset 0","p.fastSymbol tree table offset",2);
  prefix=once(prefix,"p.symbol p.mapTree 32 offset 0","p.fastSymbol p.mapTree p.mapPrefix offset");
  const extraOpcode=`/-- The opcode tree uses nine-bit branches; ordinary trees use eight. -/
private def Packet.fastOpcode (p : Packet) (offset : Nat) : Nat × Nat :=
  let entry := digit 16 p.opPrefix (p.window offset 8)
  let branch := entry % 512
  let used := entry / 512
  if branch < 256 then (branch, offset + used)
  else p.opcode 24 (offset + used) (branch - 256)

`;
  prefix=once(prefix,"def Packet.destination (p : Packet)",extraOpcode+"def Packet.destination (p : Packet)");
  prefix=many(prefix,"p.opcode 32 offset 0","p.fastOpcode offset",2);
  prefix=many(prefix,"p.natural p.keepTree j","p.natural p.keepTree p.keepPrefix j",2);
  prefix=many(prefix,"p.field p.oldTree 96 j","p.field p.oldTree p.oldPrefix 96 j",1);
  prefix=many(prefix,"p.field p.pathTree 24","p.field p.pathTree p.pathPrefix 24",3);
  let count=0;
  tail=(marker+tail).replace(/⟨page, (0x[0-9a-f]+(?:, 0x[0-9a-f]+){5})⟩/g,(_,fields)=>{count++;let trees=fields.split(", ").map(x=>BigInt(x));return "⟨page, "+fields+", "+trees.slice(0,5).map((x,i)=>table(x,i===0?9:8,i===0?256:128)).join(", ")+"⟩";});
  if(count!==8)throw Error("unexpected packet count "+count);
  const result=prefix+tail;
  if(result.split("namespace W9061608.PathCases")[1]!==source.split("namespace W9061608.PathCases")[1])throw Error("registered theorem changed");
  return result;
}
const [src,dst] = process.argv.slice(2);
const source=fs.readFileSync(src,'utf8');
const hash=s=>createHash('sha256').update(s,'utf8').digest('hex');
if(hash(source)!=='5012c89105e5a68726981349496645ba3187a335b6cc4fe43dac8c4b1fe049b8')throw Error('wrong source');
const output=materialize(source);
if(hash(output)!=='deb12f0c94013a228b86a629b0ecd8d31c21be427e1fe223c318856ea95315d3')throw Error('wrong output');
fs.writeFileSync(dst,output);
console.log(hash(output));
