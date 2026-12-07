import fs from 'node:fs';
function shortObstructions(certs,embeddings){
 const W=certs.map(c=>c.certificate);
 let s=`import OddDiameterChords\nimport Mathlib.Tactic.NormNum\nset_option linter.unusedSimpArgs false\n\nnamespace Erdos132.FiveSeedObstructions\nopen OddDiameterChords\n\ndef gram (o a b : Point) : ℝ := sq o a+sq o b-sq a b\n\ndef det3 (a b c d e f g h i : ℝ) : ℝ := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)\n\nset_option maxHeartbeats 0 in\ntheorem minor_zero (o a b c d e f : Point) :\n    det3 (gram o a d) (gram o a e) (gram o a f)\n         (gram o b d) (gram o b e) (gram o b f)\n         (gram o c d) (gram o c e) (gram o c f) = 0 := by\n  simp only [det3,gram,sq,q,Prod.fst_sub,Prod.snd_sub]\n  ring\n\nprivate theorem sq_symm (a b : Point) : sq a b=sq b a := by\n  simp only [sq,q,Prod.fst_sub,Prod.snd_sub]\n  ring\n\nprivate theorem sq_self (a : Point) : sq a a=0 := by simp [sq,q]\n`;
 const idx=(n,i,j)=>{const a=Math.min(i,j),b=Math.max(i,j);return a*(2*n-a-1)/2+b-a-1;};
 for(let ci=0;ci<W.length;ci++){const w=W[ci],n=w.w.length===15?6:7,edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j,+w.w[idx(n,i,j)]]);
 const factors=w.factors.map(([i,j])=>j<0?'(d'+i+')':'(d'+i+'-d'+j+')');
 s+=`set_option maxHeartbeats 0 in\ntheorem forbidden${ci} (${Array.from({length:n},(_,i)=>'p'+i).join(' ')} : Point) (d0 d1 d2 d3 d4 : ℝ)\n`;
 for(let z=0;z<w.factors.length;z++){const[a,b]=w.factors[z];s+=`    (nz${z} : d${a}${b<0?'≠0':'≠d'+b})\n`;}
 for(const[i,j,h]of edges)s+=`    (e${i}${j} : sq p${i} p${j}=d${h})\n`;
 s+='    : False := by\n';for(const[i,j,h]of edges)s+=`  have e${j}${i} : sq p${j} p${i}=d${h} := (sq_symm _ _).trans e${i}${j}\n`;
 const used=[];for(let k=0;k<w.terms.length;k++){const [weight,r,c]=w.terms[k];s+='  have m'+k+' := minor_zero p0 '+r.concat(c).map(i=>'p'+i).join(' ')+'\n';used.push('m'+k);}
 s+=`  simp only [gram,det3,sq_self,${edges.flatMap(([i,j])=>['e'+i+j,'e'+j+i]).join(',')}] at ${used.join(' ')}\n`;
 const combine=w.terms.map(([q],k)=>(k===0?(q<0?'- ':''):(q<0?' - ':' + '))+Math.abs(q)+' * m'+k).join(' ');
 s+=`  have identity : (${w.factor}:ℝ)*${factors.join('*')}=0 := by\n    linear_combination ${combine}\n  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (${w.factor}:ℝ)≠0) ${w.factors[0][1]<0?'nz0':'(sub_ne_zero.mpr nz0)'}) ${w.factors[1][1]<0?'nz1':'(sub_ne_zero.mpr nz1)'}) ${w.factors[2][1]<0?'nz2':'(sub_ne_zero.mpr nz2)'}) identity\n\n`;
 }
 s+=`/-- Encoded words store the source's lexicographic upper triangle, five hues, low digit first. -/\ndef hue (n w : Nat) (i j : Fin n) : Fin 5 :=\n  let a := min i.val j.val\n  let b := max i.val j.val\n  Fin.ofNat 5 ((w / 5^(a*(2*n-a-1)/2+b-a-1))%5)\n\ndef Realized (n w : Nat) : Prop := ∃ p : Fin n → Point, ∃ d : Fin 5 → ℝ,\n  (∀ h, 0<d h) ∧ Function.Injective d ∧ ∀ i j, i≠j → sq (p i) (p j)=d (hue n w i j)\n\n`;
 const eWord=(w)=>[...w].reverse().reduce((a,c)=>a*5n+BigInt(c),0n).toString();
 for(let k=0;k<embeddings.length;k++){const e=embeddings[k],w=W[e.obstruction],sites=e.sites,hs=e.hues,n=sites.length;
 s+=`set_option maxRecDepth 8000 in\nset_option maxHeartbeats 0 in\ntheorem extra${k} : ¬Realized 9 ${eWord(e.word)} := by\n  rintro ⟨p,d,pos,inj,matchEdges⟩\n  apply forbidden${e.obstruction} ${sites.map(i=>'(p '+i+')').join(' ')} ${hs.map(h=>'(d '+h+')').join(' ')}\n`;for(const [h,j]of w.factors){if(j<0)s+='  · exact ne_of_gt (pos '+hs[h]+')\n';else s+='  · exact fun eq => (by decide : ('+hs[h]+':Fin 5)≠'+hs[j]+') (inj eq)\n';}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 const a=sites[i],b=sites[j],v=+e.word[idx(9,a,b)];if(hs[+w.w[idx(n,i,j)]]!==v)throw Error('bad embedding');
 s+=`  · have label : hue 9 ${eWord(e.word)} ${a} ${b} = ${v} := by decide +kernel\n    exact (matchEdges ${a} ${b} (by decide)).trans (congrArg d label)\n`;}
 }s+='end Erdos132.FiveSeedObstructions\n'+['minor_zero','forbidden0','forbidden1','forbidden2','extra0','extra1','extra2','extra3','extra4'].map(x=>'#print axioms Erdos132.FiveSeedObstructions.'+x).join('\n')+'\n';return s;
}
const [input,out]=process.argv.slice(2); if(!input||!out)throw Error("Usage: node emit_obstructions.mjs signed-identities.json FiveSeedObstructions.lean"); const data=JSON.parse(fs.readFileSync(input,"utf8")); fs.writeFileSync(out,shortObstructions(data.certificates,data.embeddings));
