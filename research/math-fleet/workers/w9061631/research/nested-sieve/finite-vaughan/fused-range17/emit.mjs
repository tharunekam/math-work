import {readFileSync,writeFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const [fixturePath,headerPath,outputPath]=process.argv.slice(2);
function gitBlob(id){return execFileSync('git',['cat-file','blob',id],{encoding:'utf8',maxBuffer:10e6})}
const fixture=JSON.parse(readFileSync(fixturePath,'utf8')),header=readFileSync(headerPath,'utf8');
function fusedSource(template,vaughan,screened,header,fx){
const chunks=[],C=278460,H=8952879122460,W=11264,ms=fx.masks,fxMap=new Map(ms.map(z=>[z.m,z])),lines=template.split("\n");
function segment(i,j){return lines.slice(i,j).join("\n")+"\n"}
function pack(a,width){let data=[];for(let i=0;i<a.length;i+=32){let w=0n;for(let j=Math.min(31,a.length-1-i);j>=0;j--)w=(w<<BigInt(width))+BigInt(a[i+j]);data.push('0x'+w.toString(16))}return '#['+data.join(',')+']'}
function balance(a){if(a.length===1)return a[0];let k=Math.floor(a.length/2);return '('+balance(a.slice(0,k))+' ++ '+balance(a.slice(k))+')'}
function groupsFor(rows){let val=1;return rows.map(q=>{let x=fxMap.get(q);return '('+q+','+x.mask+')'}).join(',')}
function basis(q,mask){let b=0n;let stride=H%q;for(let j=0;j<q;j++)if((BigInt(mask)>>BigInt((stride*j)%q))&1n)b+=1n<<BigInt(j);let length=W+q;return b*((1n<<BigInt(Math.ceil(length/q)*q))-1n)/((1n<<BigInt(q))-1n)% (1n<<BigInt(length))}
chunks.push(lines[0],lines[1],"/-! The canonical weighted goal through 10^17. Composite Vaughan congruences fuse into the 25 original masks. A finite displacement table selects one arithmetic witness on each residual occupied bit. All selections are checked by the kernel. -/","");
chunks.push(vaughan.slice(vaughan.indexOf("namespace SierpinskiVaughan"),vaughan.indexOf("private theorem zero_iff"))+"end SierpinskiVaughan\n",header);
for(const [n,a,b] of [["offsets",fx.disps,fx.stat.dispBits],["owners",fx.slots,fx.stat.slotBits],["packet",fx.palette.map(([r,s,t])=>r+s*4096+t*4096**2),36]])chunks.push(`private def ${n} : Array ℕ := ${pack(a,b)}\n`);
chunks.push(`def chosen (n : ℕ) : Witness :=\n  let k := n/278460\n  let d := unpack offsets ${fx.stat.dispBits} (k%${fx.stat.H})\n  let j := (k%${fx.stat.P}+d*(1+k/${fx.stat.H}%${fx.stat.P-1}))%${fx.stat.P}\n  let id := unpack owners ${fx.stat.slotBits} j\n  let w := unpack packet 36 id\n  ⟨w%4096,(w>>>12)%4096,w>>>24⟩\n`);
for(const o of ms)if(o.terms.length){
 const witnesses=o.terms.map(([_k,_a,_q,r,s,t])=>`⟨${r},${s},${t}⟩`);chunks.push(`def ws${o.m} : List Witness := [${witnesses.join(',')}]\n`);
 chunks.push(`theorem cert${o.m} : valid ${o.m} ${o.old} ${o.mask} ws${o.m}=true := by decide +kernel\n`);
}
chunks.push("end SierpinskiFused\n",segment(8,141),"namespace SierpinskiFiniteRange17\n","def good (n : ℕ) : Bool := decide (n=1) || SierpinskiFused.accepts n (SierpinskiFused.chosen n)\n",segment(158,163),`theorem good_weight {n : ℕ} (hn : n≠1) (h : good n=true) : SierpinskiVaughan.weighted n := by\n  apply SierpinskiFused.accepts_sound (w := SierpinskiFused.chosen n)\n  simpa [good,hn] using h\n\nend SierpinskiFiniteRange17\n`);
let geom=segment(178,513);
for(const o of ms){const pat=new RegExp('def pat'+o.m+' : BasisPattern := ⟨'+o.m+',\\d+,([0-9]+),0x[0-9a-f]+⟩');geom=geom.replace(pat,(_,inv)=>`def pat${o.m} : BasisPattern := ⟨${o.m},${o.mask},${inv},0x${basis(o.m,o.mask).toString(16)}⟩`);}
geom=geom.replace(/(\d+),(\d+)\)/g,(got,m,bit)=>{let o=fxMap.get(+m);return o&&bit===o.old?m+','+o.mask+')':got});
const fast=screened.slice(screened.indexOf("private def basisRowFast "),screened.indexOf("private def screenRows "));
geom=geom.replace("def bitmap (r : ℕ) : ℕ :=",fast+"def bitmap (r : ℕ) : ℕ :=").replace("intersection (tables.map (fun e => basisRow stride width e r))","intersection (tables.map (fun e => basisRowFast width e r))").replace("rw [row_sound he ht, ← heq]","rw [basisRowFast_eq stride width e r,row_sound he ht, ← heq]");
chunks.push(geom);
let pr=[1],period=C;for(const q of [23,43,29]){let b=BigInt(fxMap.get(q).mask),ne=[];for(const r of pr)for(let j=0;j<q;j++){let z=r+period*j;if((b>>BigInt(z%q))&1n)ne.push(z)}pr=ne;period*=q;}pr.sort((a,b)=>a-b);
const parts=[];for(let i=0;i<pr.length;i+=4){let j=i/4;parts.push("fusedPart"+j);chunks.push(`private def fusedPart${j} : List ℕ := [${pr.slice(i,i+4).join(',')}]\nset_option maxRecDepth 20000 in\nset_option maxHeartbeats 40000000 in\nprivate theorem passPart${j} : fusedPart${j}.all (fun r => scan restMasks prefixMod r)=true := by decide +kernel\n`);}
chunks.push(`def residues : List ℕ := ${balance(parts)}\n`,`set_option maxRecDepth 20000 in\nset_option maxHeartbeats 6000000 in\ntheorem all_chunks : residues.all (fun r => scan restMasks prefixMod r)=true := by\n  simp only [residues,List.all_append,${parts.map((_,i)=>"passPart"+i).join(',')},Bool.true_and]\n`,`set_option maxRecDepth 20000 in\nset_option maxHeartbeats 100000000 in\ntheorem prefix_checked : walk (fun r => decide (r ∈ residues)) prefixMasks 278460 1=true := by decide +kernel\n\nend SierpinskiBitmapRange17\n`,segment(1695,1726));
chunks.push(lines[1835],"  intro p low high base masks","  change SierpinskiVaughan.weighted p","  by_contra missing");
for(const o of ms){chunks.push(`  have old${o.m} : (${o.old}:ℕ).testBit (p%${o.m})=true :=\n    List.all_eq_true.mp masks (${o.m},${o.old}) (by decide +kernel)`);
 if(o.terms.length)chunks.push(`  have cut${o.m} := SierpinskiFused.tighten SierpinskiFused.cert${o.m} base old${o.m} missing`);}
chunks.push("  have pass : SierpinskiFiniteRange17.passes (SierpinskiBitmapRange17.headMasks++SierpinskiBitmapRange17.tailMasks) p=true := by","    simp only [SierpinskiFiniteRange17.passes,SierpinskiBitmapRange17.headMasks,SierpinskiBitmapRange17.tailMasks,List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]","    tauto","  exact missing (SierpinskiFiniteRange17.good_weight (by omega) (SierpinskiBitmapRange17.checked_good high base pass))","");
return chunks.join("\n")
}
const out=fusedSource(gitBlob('f3633add660d45a41dd75ed8c9ba0264146d5f7b'),gitBlob('21a488d23963544795062ff7bfe47d5db4e8cdbd'),gitBlob('14a0b519a0fa6bb4189f95cbb38485da08d5d603'),header,fixture);
if(createHash('sha256').update(out).digest('hex')!=='316b86109c4754aae04990c2dc9e76e8de0133b0eb6aef3a88d0c8d46af83455')throw new Error('Generated bytes differ');
writeFileSync(outputPath,out);
