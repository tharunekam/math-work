import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [input,output]=process.argv.slice(2);
function emitOrder21(packet,bytes){
 const pages=[],wordPages=[],raw=packet.words.map(s=>BigInt("0x"+s)),unit=105n;
 for(let i=0;i<bytes.length;i+=256){let v=0n;for(let j=Math.min(i+256,bytes.length)-1;j>=i;j--)v=(v<<8n)+BigInt(bytes[j]);pages.push(v)}
 for(let i=0;i<raw.length;i+=16){const part=raw.slice(i,i+16);if(part.some(x=>x>=(1n<<unit)))throw Error("permutation width");wordPages.push(part.reduceRight((v,x)=>(v<<unit)|x,0n))}
 for(let i=0;i<raw.length;i++)if(((wordPages[i>>4]>>BigInt(105*(i%16)))% (1n<<105n))!==raw[i])throw Error("dictionary row");
 for(let i=0;i<bytes.length;i++)if(Number((pages[i>>8]>>BigInt(8*(i%256)))&255n)!==bytes[i])throw Error("tape byte");
 const ns="W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21";
 const ls=["import ForcedTape","",`namespace ${ns}`,"open W402.LongestPath.Fixed.LocalCertificate","open W402.LongestPath.Fixed.LocalCertificate.ForcedWire",""];
 function emit(tag,vals){
  let seq=0;
  function item(a,b){if(a+1===b)return "0x"+vals[a].toString(16);const mid=(a+b)>>1;return `(if i < ${mid} then ${item(a,mid)} else ${item(mid,b)})`}
  function tree(a,b){const nm=tag+seq++;if(b-a<=8){ls.push(`private def ${nm} (${b-a===1?"_i":"i"} : Nat) : Nat := ${item(a,b)}`);return nm}const mid=(a+b)>>1,left=tree(a,mid),right=tree(mid,b);ls.push(`private def ${nm} (i : Nat) : Nat := if i < ${mid} then ${left} i else ${right} i`);return nm}
  return tree(0,vals.length)
 }
 const tape=emit("t",pages),words=emit("w",wordPages);
 ls.push("",`private def word (i : Nat) := (${words} (i/16) >>> (105*(i%16))) % (2^105)`,
  `private def packet : Tape := ⟨${tape},word,${packet.slotBits},${packet.wordBits}⟩`,"",
  "set_option maxRecDepth 100000 in","set_option maxHeartbeats 0 in",
  "private theorem checked : (packet.run 21 128 (PackedBoard.pack (pathDiagram 21))).isSome = true := by",
  "  decide +kernel","","theorem root_excluded : Excluded 21 (PackedBoard.pack (pathDiagram 21)) :=",
  "  packet.excludes 21 128 _ checked","",`end ${ns}`,"");return ls.join("\n")
}
const p=JSON.parse(readFileSync(input,'utf8')),s=emitOrder21(p,Buffer.from(p.tape,'base64'));
if(createHash('sha256').update(s).digest('hex')!=='0589cab5ea7e40f527ca415db0f36e1ef9e46ae9f1c6dca052645d626c9d2b73')throw Error('wrong source');
writeFileSync(output,s);
