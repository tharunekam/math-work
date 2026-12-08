import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function buildHybrid(original,spanning,example){
 const packetStart=original.indexOf("namespace W402.LongestPath.Fixed.P21\n");
 const localStart=spanning.indexOf("namespace W402.LongestPath.Fixed.LocalCertificate\n");
 const bridge=example.indexOf("theorem bounded_two_defects_upto_local"),stop=example.indexOf("theorem up_to_thirteen",bridge);
 if(packetStart<0||localStart<0||bridge<0||stop<0)throw Error("missing immutable module boundary");
 const join=original.slice(0,packetStart)+spanning.slice(localStart)+ "\nnamespace W402.LongestPath.Fixed\nopen SimpleGraph\n\n"+example.slice(bridge,stop)+
 `theorem bounded_two_defects : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),\n    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →\n    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →\n    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by\n  apply bounded_two_defects_upto_local 21 (by decide)\n  intro order lo hi\n  interval_cases order\n`+
 Array.from({length:18},(_,i)=>`  · exact excluded_of_packet P${String(i+3).padStart(2,'0')}.packet P${String(i+3).padStart(2,'0')}.checked\n`).join('')+
 `  · exact LocalCertificate.ForcedWire.Spanning21.root_excluded\n\nend W402.LongestPath.Fixed\n\n`+original.slice(original.lastIndexOf("theorem OMA.solution"));
 if((join.match(/theorem OMA.solution/g)??[]).length!==1)throw Error("final export count");
 return join
}
function radixPages(source){
 const base=91n,note="namespace W9061608.PackedNumerals\n\ndef value (s : String) : Nat :=\n  s.toList.foldl (fun acc c =>\n    let k := c.toNat\n    acc * 91 + (if k < 92 then k - 35 else k - 36)) 0\n\nend W9061608.PackedNumerals\n\n",stats={constants:0,bits:0,old:0,encoded:0},e=source.indexOf("namespace W402.");
 if(e<0)throw Error("missing source boundary");
 const out=source.replace(/\b0x[0-9a-fA-F]{64,}\b/g,x=>{let a=BigInt(x),digits='';const target=a;while(a){const d=Number(a%base);digits=String.fromCharCode(d<57?d+35:d+36)+digits;a/=base}
  let checked=0n;for(const ch of digits){const k=ch.charCodeAt(0);if(k<35||k===92||k>126)throw Error("invalid radix");checked=checked*91n+BigInt(k<92?k-35:k-36)}if(checked!==target)throw Error("numeric page mismatch");stats.constants++;stats.old+=x.length;stats.encoded+=digits.length;stats.bits+=target.toString(2).length;
  return '(W9061608.PackedNumerals.value "'+digits+'")'
 });
 if(out.slice(0,e)!==source.slice(0,e)||!out.slice(e).startsWith("namespace W402."))throw Error("changed module prologue");return {source:out.slice(0,e)+note+out.slice(e),stats}
}
const [older,spanning,example,target]=process.argv.slice(2);
if(!target)throw Error('usage: node combine.mjs Sparse.lean StandaloneSpanning21.lean BoundedThirteen.lean OUTPUT');
const read=p=>readFileSync(p,'utf8'),hash=s=>createHash('sha256').update(s).digest('hex');
const a=read(older),b=read(spanning),c=read(example);
if(hash(a)!=='84b4afcc16b1a4b51d1390777199bdc6feda35569d21007636e4638256f6f0fb'||hash(b)!=='7366ef9a446ddd62e13d8f17064cd7f13a1ac414fa17ba27b7929f19a6e36c18'||hash(c)!=='23772f3eed29c9c5f112a886b5ed12b593edb56d5f5f90aa180c4ef1ff6c570e')throw Error('immutable mathematical prerequisite differs');
const large=buildHybrid(a,b,c),result=radixPages(large);
if(hash(result.source)!=='5b3329206a02d25657747f429678d2d9297d8f52886465a43d074ab8d4fdb3a1'||Buffer.byteLength(result.source)!==470093)throw Error('final source differs');
writeFileSync(target,result.source);
console.log(JSON.stringify({bytes:Buffer.byteLength(result.source),sha256:hash(result.source),pages:result.stats}));
