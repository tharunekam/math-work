import {readFileSync,writeFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const [fixture,algebra,header,out]=process.argv.slice(2);
const blob=id=>execFileSync('git',['cat-file','blob',id],{encoding:'utf8',maxBuffer:10e6});
function emitRange19(template,screened,algebra,header,fx){
const C=278460,H=8952879122460,W=1117184,ms=fx.masks,mBy=new Map(ms.map(x=>[x.m,x])),G=fx.groups,st=fx.stat,mint=st.minimumThresholdFor108,out=[],ls=template.split("\n");
const seg=(i,j)=>ls.slice(i,j).join("\n")+"\n",opts="set_option maxRecDepth 20000 in\nset_option maxHeartbeats 40000000 in\n";
function pack(a,width){let chunks=[];for(let i=0;i<a.length;i+=32){let w=0n;for(let j=Math.min(31,a.length-1-i);j>=0;j--)w=(w<<BigInt(width))+BigInt(a[i+j]);chunks.push('0x'+w.toString(16))}return '#['+chunks.join(',')+']'}
function balance(a){if(a.length===1)return a[0];let k=Math.floor(a.length/2);return '('+balance(a.slice(0,k))+' ++ '+balance(a.slice(k))+')'}
out.push("import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1","import Mathlib.Tactic.Tauto","","/-! The registered 10^17 weighted leaf follows from a stronger first-disjunct result through 10^19. Composite Vaughan moduli fuse into the 25 masks, 63 further conductor groups handle most occupied positions and the remaining 10,302 positions each have one checked arithmetic certificate. -/","",algebra.replaceAll("1000000000000",String(mint)),header.replaceAll("1000000000000",String(mint)));
const width=st.coefficientBits,B=2**width;for(const [name,data,bits] of [["offsets",fx.disps,st.dispBits],["owners",fx.slots,st.slotBits],["packet",fx.palette.map(([r,s,t])=>r+s*B+t*B**2),3*width]])out.push(`private def ${name} : Array ℕ := ${pack(data,bits)}\n`);
out.push(`def chosen (n : ℕ) : Witness :=\n  let k := n/278460\n  let d := unpack offsets ${st.dispBits} (k%${st.H})\n  let j := (k%${st.P}+d*(1+k/${st.H}%${st.P-1}))%${st.P}\n  let id := unpack owners ${st.slotBits} j\n  let w := unpack packet ${3*width} id\n  ⟨w%${B},(w>>>${width})%${B},w>>>${2*width}⟩\n`);
for(const z of ms)if(z.terms.length){let w=z.terms.map(([_k,_a,_q,r,s,t])=>`⟨${r},${s},${t}⟩`);out.push(`def ws${z.m} : List Witness := [${w.join(',')}]\ntheorem cert${z.m} : valid ${z.m} ${z.old} ${z.mask} ws${z.m}=true := by decide +kernel\n`)}
for(const o of G){const b=o.rows.reduce((n,[k])=>n|(1n<<BigInt(k)),0n),ws=o.rows.map(([_k,[_q,r,s,t]])=>`⟨${r},${s},${t}⟩`);out.push(`private def group${o.m} : Group := ⟨${o.m},0x${b.toString(16)},[${ws.join(',')}]⟩\n${opts}private theorem safe${o.m} : groupValid group${o.m}=true := by decide +kernel\n`)}
out.push(`def groups : List Group := [${G.map(z=>"group"+z.m).join(",")}]\nprivate theorem safeBank : groups.all groupValid=true := by\n  simp only [groups,List.all_cons,List.all_nil,${G.map(z=>"safe"+z.m).join(",")},Bool.true_and]\n`,
String.raw`theorem some_group_sound {n : ℕ} (base : n%278460=1)
    (ok : groups.any (groupHit (n/278460))=true) : SierpinskiVaughan.weighted n := by
  obtain ⟨g,mem,hit⟩ := List.any_eq_true.mp ok
  exact group_sound (List.all_eq_true.mp safeBank g mem) base hit

end SierpinskiFused`,seg(14,204),"namespace SierpinskiFiniteRange19\n",
`def good (n : ℕ) : Bool := decide (n=1) || (SierpinskiFused.groups.any (SierpinskiFused.groupHit (n/278460)) || SierpinskiFused.accepts n (SierpinskiFused.chosen n))\n`,seg(223,228),String.raw`theorem good_weight {n : ℕ} (hn : n≠1) (base : n%278460=1) (hc : good n=true) :
    SierpinskiVaughan.weighted n := by
  have cases' : n=1 ∨ (SierpinskiFused.groups.any (SierpinskiFused.groupHit (n/278460))=true ∨ SierpinskiFused.accepts n (SierpinskiFused.chosen n)=true) := by
    simpa only [good,Bool.or_eq_true,decide_eq_true_eq] using hc
  rcases cases'.resolve_left hn with cover | selected
  · exact SierpinskiFused.some_group_sound base cover
  · exact SierpinskiFused.accepts_sound selected
end SierpinskiFiniteRange19`);
let geom=seg(243,580);
for(const z of ms){let q=z.m,b=0n;for(let i=0;i<q;i++)if(BigInt(z.mask)>>BigInt((H%q*i)%q)&1n)b|=1n<<BigInt(i);let exp=Math.ceil((W+q)/q)*q,rx=new RegExp("def pat"+q+" : BasisPattern := ⟨"+q+",\\d+,([0-9]+),\\n  [^\\n]+⟩");geom=geom.replace(rx,(_,inv)=>`def pat${q} : BasisPattern := ⟨${q},${z.mask},${inv},\n  (${b} * ((2^${exp}-1) / (2^${q}-1))) % 2^${W+q}⟩`)}
geom=geom.replace(/(\d+),(\d+)\)/g,(orig,m,bit)=>{let z=mBy.get(+m);return z&&bit===z.old?m+","+z.mask+")":orig});let fast=screened.slice(screened.indexOf("private def basisRowFast "),screened.indexOf("private def screenRows "));geom=geom.replace("def bitmap (r : ℕ) : ℕ :=",fast+"def bitmap (r : ℕ) : ℕ :=").replace("intersection (tables.map (fun e => basisRow stride width e r))","intersection (tables.map (fun e => basisRowFast width e r))").replace("rw [row_sound he ht, ← heq]","rw [basisRowFast_eq stride width e r,row_sound he ht, ← heq]");
out.push(geom);let pr=[1],per=C;for(const q of [23,43,29]){let fresh=[],mask=BigInt(mBy.get(q).mask);for(const a of pr)for(let i=0;i<q;i++){let p=a+per*i;if(mask>>BigInt(p%q)&1n)fresh.push(p)}pr=fresh;per*=q}pr.sort((a,b)=>a-b);
let pp=[];for(let i=0;i<pr.length;i+=2){let j=i/2;pp.push("fusedPart"+j);out.push(`private def fusedPart${j} : List ℕ := [${pr.slice(i,i+2).join(',')}]\n${opts}private theorem passPart${j} : fusedPart${j}.all (fun r => scan restMasks prefixMod r)=true := by decide +kernel\n`)}
out.push(`def residues : List ℕ := ${balance(pp)}\n`,`set_option maxRecDepth 20000 in\nset_option maxHeartbeats 12000000 in\ntheorem all_chunks : residues.all (fun r => scan restMasks prefixMod r)=true := by\n  simp only [residues,List.all_append,${pp.map((z,i)=>"passPart"+i).join(",")},Bool.true_and]\n`,`${opts}theorem prefix_checked : walk (fun r => decide (r ∈ residues)) prefixMasks 278460 1=true := by decide +kernel\n\nend SierpinskiBitmapRange19\n`,seg(1762,1793),"namespace SierpinskiFusedResult\n",`def original : List (ℕ × ℕ) := [${ms.map(z=>`(${z.m},${z.old})`).join(",")}]\n`,`def fullMask (p : ℕ) : Bool := original.all (fun v => v.2.testBit (p%v.1))\n`);
out.push(`private theorem above_small_origin {p : ℕ} (one : p≠1) (base : p%278460=1) (masks : fullMask p=true) : ${mint}≤p := by\n  by_contra! small\n  let k := p/278460\n  have kr : k<9 := by dsimp [k]; omega\n  have eqn : p=278460*k+1 := by\n    have h := (Nat.mod_add_div p 278460).symm\n    simpa only [base,Nat.add_comm 1] using h\n  have receipt : (List.range 9).all (fun j => decide (j=0) || !(fullMask (278460*j+1)))=true := by decide +kernel\n  have row := List.all_eq_true.mp receipt k (List.mem_range.mpr kr)\n  have keep : fullMask (278460*k+1)=true := by simpa only [←eqn] using masks\n  have zero : k=0 := by simpa only [keep,Bool.not_true,Bool.or_false,decide_eq_true_eq] using row\n  exact one (by simpa only [zero,Nat.mul_zero,Nat.zero_add] using eqn)\n`);
out.push(`theorem masked_weight {p : ℕ} (unit : p≠1) (high : p≤10000000000000000000)\n    (base : p%278460=1) (masks : fullMask p=true) : SierpinskiVaughan.weighted p := by\n  by_contra missing\n  change original.all (fun v => v.2.testBit (p%v.1))=true at masks`);
for(const z of ms){out.push(`  have old${z.m} : (${z.old}:ℕ).testBit (p%${z.m})=true :=\n    List.all_eq_true.mp masks (${z.m},${z.old}) (by decide +kernel)`);if(z.terms.length)out.push(`  have cut${z.m} := SierpinskiFused.tighten SierpinskiFused.cert${z.m} base old${z.m} missing`)}
out.push("  have pass : SierpinskiFiniteRange19.passes (SierpinskiBitmapRange19.headMasks++SierpinskiBitmapRange19.tailMasks) p=true := by\n    simp only [SierpinskiFiniteRange19.passes,SierpinskiBitmapRange19.headMasks,SierpinskiBitmapRange19.tailMasks,List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]\n    tauto\n  exact missing (SierpinskiFiniteRange19.good_weight unit base (SierpinskiBitmapRange19.checked_good high base pass))\n",String.raw`theorem strong_first_divisor {p : ℕ} (unit : p≠1) (high : p≤10000000000000000000)
    (base : p%278460=1) (masks : fullMask p=true) :
    ∃ x a b : ℕ, p<5*x ∧ 3*x≤p ∧ 108*(5*x-p)≤p ∧ a∣x ∧ b∣x ∧ (5*x-p)∣a+b := by
  obtain ⟨x,lo,hi,tight,a,b,ad,bd,fit⟩ := masked_weight unit high base masks
  exact ⟨x,a,b,lo,hi,tight (above_small_origin unit base masks),ad,bd,fit⟩

theorem all_egyptian_through_nineteen {n : ℕ} (low : 2≤n) (high : n≤10000000000000000000) :
    SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n := by
  obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  apply FiveTrial.of_divisor (by omega : 0<n) pn
  by_cases base : p%278460=1
  · by_contra absent
    have masks := NestedFiveTrial.surviving_masks hp base absent
    have bound := (Nat.le_of_dvd (by omega : 0<n) pn).trans high
    obtain ⟨x,a,b,lo,hi,_,ad,bd,fit⟩ := strong_first_divisor hp.ne_one bound base masks
    obtain ⟨X,r,u,v,hX,hr,off,eqn,du,dv⟩ := NestedFiveTrial.from_first_denominator hp
      ⟨x,lo,by omega,a,b,ad,bd,Or.inl fit⟩
    exact absent (FiveTrial.from_factor_pair hp.pos X r u v hX hr off eqn du dv)
  · exact FiveTrial.prime_outside_stewart hp base

end SierpinskiFusedResult

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1.H1 := by
  intro p low high base masks
  obtain ⟨x,a,b,lo,hi,_,ad,bd,fit⟩ := SierpinskiFusedResult.strong_first_divisor
    (by omega : p≠1) (by omega : p≤10000000000000000000) base masks
  exact ⟨x,lo,by omega,a,b,ad,bd,Or.inl fit⟩
`);
return out.join("\n")
}
const s=emitRange19(blob('bc9f0bab5214740a21a56686fe9adfe2cd06326e'),blob('14a0b519a0fa6bb4189f95cbb38485da08d5d603'),readFileSync(algebra,'utf8'),readFileSync(header,'utf8'),JSON.parse(readFileSync(fixture,'utf8')));
if(createHash('sha256').update(s).digest('hex')!=='a46eccbf92c250175bf0e5b84f71ce46dfc990cf3468d5f7e6d8c9256e1ee3a8')throw Error('Generated bytes differ');
writeFileSync(out,s);
