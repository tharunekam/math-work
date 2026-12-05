// Independent exact physical rank repacking. No theorem acceptance claim.
// Input: research/math-fleet/workers/w40/runs/20261204T2003Z/resume-g2/world-board/minimal147/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean
// Blob 3afe14a171456468c32c4c863961dad1abf40c7c; source sha256 a57204fcfd6b103fc80f464c309230e68c0594e18f239dc62ae66cea96a3f6d0
// Replayed results: {"stages":147,"ranks":35161,"distinct_ranks":8779,"old_tape_bytes":76354,"new_tape_bytes":151357,"candidate_bytes":424757,"source_bytes":349754,"old_encoded_bits":293388,"old_estimated_64bit_limb_shifts":1126180,"new_word_count":8791,"new_max_word_bits":56,"new_nonzero_shifts":26373,"new_estimated_64bit_limb_shifts":26373,"headerCounts":{"0":2178,"1":2715,"2":2754,"3":3039,"4":3712,"5":4834,"6":5736,"7":5060,"8":3119,"9":1164,"10":237,"11":52,"12":71,"13":10,"14":480},"roundtrip":true}
function generate(src){
const tape=src.match(/namespace W40RiceTape\n[\s\S]*?end W40RiceTape/)[0];let stages=[], oldWork=0,oldBits=0,headerCounts={};
function head(w){let x=Number(w&7n);if(x!==7)return [3,[1,5,3,7,2,6,4][x]];for(let [l,v,b] of [[4,7,0],[5,15,8],[6,31,9],[7,63,14],[8,127,10],[9,255,12],[10,511,11]])if(Number(w&((1n<<BigInt(l))-1n))===v)return [l,b];return [10,13]}
for(let m of tape.matchAll(/\((\d+),(0x[0-9a-f]+|\d+)\)/g)){
if(!m[2].startsWith("0x"))continue;
let n=+m[1], w=BigInt(m[2]), base=0, a=[];if(n<1||n>240)throw Error("stage count");oldBits+=w.toString(2).length;
for(let j=0;j<n;j++){let [l,b]=head(w),len=w===0n?0:w.toString(2).length;oldWork+=Math.ceil(len/64)*2;headerCounts[b]=(headerCounts[b]||0)+1;w>>=BigInt(l);let payload=Number(w&((1n<<BigInt(b))-1n));w>>=BigInt(b);let v=b===14?payload:base+(2**b)-1+payload;if(v<0||v>=8779)throw Error("rank "+v);a.push(v);base=v+1}if(w!==0n)throw Error("trailing payload");stages.push(a);
}
if(stages.length!==147||stages.reduce((n,s)=>n+s.length,0)!==35161)throw Error("wrong tape");
let words=0,maxBits=0,packed=stages.map(a=>{let ws=[];for(let i=0;i<a.length;i+=4){let w=0n;for(let k=0;k<4&&i+k<a.length;k++)w|=BigInt(a[i+k])<<BigInt(14*k);words++;maxBits=Math.max(maxBits,w.toString(2).length);ws.push(w)}let recovered=ws.flatMap(w=>[0,1,2,3].map(k=>Number((w>>BigInt(14*k))&16383n))).slice(0,a.length);if(recovered.some((v,i)=>v!==a[i]))throw Error("roundtrip");return [a.length,ws]});
let code="namespace W40RiceTape\n\n/-- Four absolute ranks per machine-sized natural; exact original stage order. -/\ndef decodeWord (w : Nat) : List Nat :=\n  [w % 16384, (w >>> 14) % 16384, (w >>> 28) % 16384, w >>> 42]\n";
for(let i=0;i<packed.length;i+=8){let page=packed.slice(i,i+8);code+=`private def page${i/8} : Array (Nat × List Nat) := #[${page.map(([n,ws])=>`(${n},[${ws.map(w=>"0x"+w.toString(16)).join(",")}])`).join(",")}]\n`}
code+=`def pages : Array (Array (Nat × List Nat)) := #[${Array.from({length:Math.ceil(packed.length/8)},(_,i)=>"page"+i).join(",")}]\ndef piece (i : Nat) : List Nat :=\n  let (n,ws) := (((pages[i/8]?).getD #[])[i%8]?).getD (0,[])\n  (ws.flatMap decodeWord).take n\n\ndef span (start count : Nat) := (List.range count).flatMap fun t => piece (start+t)\nend W40RiceTape`;
let candidate=src.replace(tape,code), bytes=x=>[...x].reduce((n,c)=>n+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0);
return {tape,code,candidate,report:{stages:stages.length,ranks:35161,distinct_ranks:new Set(stages.flat()).size,old_tape_bytes:bytes(tape),new_tape_bytes:bytes(code),candidate_bytes:bytes(candidate),source_bytes:bytes(src),old_encoded_bits:oldBits,old_estimated_64bit_limb_shifts:oldWork,new_word_count:words,new_max_word_bits:maxBits,new_nonzero_shifts:3*words,new_estimated_64bit_limb_shifts:3*words,headerCounts,roundtrip:true}}
}
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const raw=fs.readFileSync(process.argv[2]);
const hash=x=>crypto.createHash("sha256").update(x).digest("hex");
if(hash(raw)!=="a57204fcfd6b103fc80f464c309230e68c0594e18f239dc62ae66cea96a3f6d0")throw Error("wrong source bytes");
const out=generate(raw.toString("utf8")),dest=process.argv[3];fs.mkdirSync(dest,{recursive:true});
for(const [name,code] of [["Original",out.tape],["SmallNat",out.code]])fs.writeFileSync(path.join(dest,"Tape"+name+".lean"),"import Lean\n"+code.replaceAll("W40RiceTape","W40Tape"+name)+"\n");
fs.writeFileSync(path.join(dest,"candidate.lean"),out.candidate);fs.writeFileSync(path.join(dest,"numerical.json"),JSON.stringify({...out.report,input_sha256:hash(raw),candidate_sha256:hash(out.candidate)},null,2)+"\n");
console.log(JSON.stringify(out.report));
