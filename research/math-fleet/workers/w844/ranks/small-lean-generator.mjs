// Adaptation of @tushargupta-hy #188865. Parameters: donor source, metadata row, absolute states.
export function endpoint(source,z,out) {
  const {t,x,y,Y,K,M,re}=z,B=70368744177663;
  const rem=n=>((n%B)+B)%B, signed=n=>n<0?'('+n+' : ℤ)':String(n);
  const sections=t=>source.split('namespace H1T'+t+'\n').slice(1).map(b=>b.split('end H1T'+t)[0]);
  const a=sections(t), common=sections(4),sec=a.slice(0,2),piY=+a[0].match(/theorem piY : Nat.primeCounting \d+ = (\d+) :=/)[1];
  let p=sections(6)[2].split('def p1 :')[0];
  const subst=(str,table)=>str.replace(/\b\d+\b/g,k=>String(table[k]??k));
  p=subst(p,{555157672301:x,8219:Y,8218:y,745090:K,6:B}).replace('(3:ℤ)',`(${piY}:ℤ)`).replace(`2400 3 (filt`, `2400 ${piY} (filt`);
  for(const m of a[2].matchAll(/def p(\d+) : C \d+ \(\d+,\d+\) := advance (\d+) (\d+) (\d+) \(\d+,\d+\) \(\d+,\d+\) p\d+/g)){
    const [,j,h,n,k]=m, pair=a=>'('+out.p[a].join(',')+')';p+=`def p${j} : C ${j} ${pair(j)} := advance ${h} ${n} ${k} ${pair(h)} ${pair(j)} p${h}\n`;}
  const count=+a[2].match(/have hn : .*\.card = (\d+) :=/)[1];
  p+=a[2].slice(a[2].indexOf('theorem quotient')).replace(new RegExp('% '+M+' = \\d+ := by'),`% ${B} = ${out.quotient} := by`).split('  have drop ')[0];
  p+=`  have drop (w : ℤ) (h : (${count}+w) % ${B} = ${count+out.quotient}) : w % ${B} = ${out.quotient} := by omega\n  exact drop _ h\n`;
  sec.push(p);
  let small=a[3].replace(/theorem inner_(\d+) : ([^\n]+?) ≡ \d+ \[ZMOD \d+\]/g,(_,r,statement)=>{const val=z.small.filter(v=>v[1]==r).reduce((c,[s,n,v])=>c+(s==='P'?v:-v),0);return `theorem inner_${r} : ${statement} ≡ ${signed(val)} [ZMOD ${B}]`}).replace(/(_ ok\d+) \d+\n/g,`$1 ${B}\n`);sec.push(small);
  let ci=a[4].replace(/(\(2\^10\)) \d+\n/,`$1 ${B}\n`).replace(/(runI \d+ \d+ 10 11) \d+ 15 /,`$1 ${B} 15 `).replace(/def i(\d+) : CI \d+ \(\d+,\d+\) := advI (\d+) (\d+) \(\d+,\d+\) \(\d+,\d+\)/g,(_,j,start,end)=>`def i${j} : CI ${j} (${out.i[j]}) := advI ${start} ${end} (${out.i[start]}) (${out.i[j]})`).replace(/(theorem catI_res : [^\n]*?)% \d+ = \d+/,`$1% ${B} = ${rem(out.cat)}`).replace(/\(Int.natCast_modEq_iff \(n := \d+\)\)/,`(Int.natCast_modEq_iff (n := ${B}))`);
  sec.push(ci);
  let mid=a[5].slice(0,a[5].indexOf('noncomputable def blockValueL'));
  const sl=+a[1].match(/\(s := (\d+)\)/)[1];
  mid+=subst(common[5].slice(common[5].indexOf('noncomputable def blockValueL'),common[5].indexOf('def m20480')),{28006150079:x,3036:y,410:re,54:sl,4:46,3:B,10:Math.ceil(Math.log2((y+1)/46))});
  for(const [j,,start,stride,width,n] of z.m){
    const b=rem(out.m[start]),c=rem(out.m[j]-out.m[start]),d=rem(out.m[j]);
    mid+=`def m${j} : QM ${j} ${d} := advM ${start} ${stride} ${Math.max(0,Math.ceil(Math.log2(stride/46)))} ${n} ${b} ${c} ${d} m${start}\n`;}
  mid+=a[5].slice(a[5].indexOf('theorem middle')).replace(/% \d+ = \d+ := by/,`% ${B} = ${rem(out.middle)} := by`).replace(/\(M := \d+\)/,`(M := ${B})`);
  sec.push(mid);
  const sp=rem(out.small+out.middle+out.cat);
  sec.push(`theorem spec_res : Spec (${y}+1) ${y} ${x} % ${B} = ${sp} := by
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (${y}+1) ${y} ${x}) ≡ ${signed(out.small)} [ZMOD ${B}] :=
    (small (fun r => H2Lmo.Inner r (${y}+1) ${y} ${x})).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ ${signed(out.small)} [ZMOD ${B}])
      (h2 : b % ${B} = ${rem(out.middle)}) (h3 : c % ${B} = ${rem(out.cat)}) :
      (a+b+c) % ${B} = ${sp} := by unfold Int.ModEq at h1; omega
  rw [parts (x := ${x}) (y := ${y}) (Re := ${re}) (by decide) (by decide)]
  exact combine _ _ _ hsm middle catI_res
theorem endpoint : Nat.primeCounting ${x} = ${out.rank} := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  have hb : Nat.primeCounting ${x} ≤ ${x}+1 := by apply Nat.count_le
  unfold remaining at hid
  omega
`); 
  return sec.map(b=>'section\nopen Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep\nnamespace W844T'+t+'\n'+b+'end W844T'+t+'\nend\n').join('\n');
}
