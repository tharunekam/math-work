function buildCandidate(original,adapter,profile,trees) {
 const B=10**21, limits=new Set([8192,16384,32768]), all=[], leaves=[], prefixIds=new Map(),prefixes=[];
 const coordinates=fs=>fs.map(([p,e])=>'('+p+','+e+')').join(',');
 function prefix(fs){
   const key=JSON.stringify(fs);
   if(prefixIds.has(key))return prefixIds.get(key);
   const name='p'+prefixIds.size;
   prefixIds.set(key,name); prefixes.push('private abbrev '+name+' : Coordinates := ['+coordinates(fs)+']');
   return name;
 }
 function check(v,why){if(!v)throw Error(why);}
 function minimum(fs,p,r) {let u=1n;for(const [q,e] of fs)u*=BigInt(q)**BigInt(e);for(let j=0;j<r;j++)u*=BigInt(p+2*j);return u}
 function walk(t,fs,r,p,z){
   if(t.kind==='interval'){check(p<t.mid&&t.mid<z,'interval');walk(t.left,fs,r,p,t.mid);walk(t.right,fs,r,t.mid,z);return}
   if(t.kind==='prime'){check(z===p+2&&p%2===1&&r>=2,'prime');
     for(let i=0;i<t.cases.length;i++)walk(t.cases[i],[...fs,[p,i+1]],r-1,p+2,B);
     check(minimum(fs,p+2,r-1)*BigInt(p)**BigInt(t.cases.length+1)>=BigInt(B),'exponent tail');return}
   check(JSON.stringify(t.fs)===JSON.stringify(fs)&&t.r===r&&t.p===p&&t.z===z,'incorrect literal block');
   if(t.kind==='leaf'){check(limits.has(t.K)&&t.nodes>0,'unsupported numeric leaf');leaves.push(t);return}
   check(t.kind==='nondeficient'&&r>0,'nondeficient node');let s=1n,u=1n;for(const [p,e]of fs){s*=(BigInt(p)**BigInt(e+1)-1n)/(BigInt(p)-1n);u*=BigInt(p)**BigInt(e)}check(s>=2n*u,'nondeficient value');
 }
 function join(items){if(items.length===1)return items[0].t;const mid=items.length>>1;return {kind:'interval',mid:items[mid].p,left:join(items.slice(0,mid)),right:join(items.slice(mid))}}
 for(let e=1;e<=26;e++){
   const bins=new Map();for(let i=0;i<profile.length;i++){
     const row=profile[i].row,fs=row.prefix;if(fs[0][1]!==e)continue;
     if(fs.length===1){check(!bins.has(row.first),'duplicate interval');bins.set(row.first,{p:row.first,z:row.stop,t:trees[i]})}
     else{const [q,v]=fs[1];if(!bins.has(q))bins.set(q,{p:q,z:q+2,t:{kind:'prime',cases:[]}});const cs=bins.get(q).t.cases;check(cs&&!cs[v-1],'duplicate exponent');cs[v-1]=trees[i]}
   }
   const cells=[...bins.values()].sort((a,b)=>a.p-b.p);let prev=5;for(const cell of cells){check(cell.p===prev,'root partition');prev=cell.z}check(prev===B,'root tail');
   const t=join(cells);walk(t,[[3,e]],8,5,B);all.push(t);
 }
 check(minimum([],5,8)*3n**27n>=BigInt(B),'three tail');
 const bound=n=>n===B?'CaseBound':String(n);
 const groups=[],groupByK=new Map();
 for(const leaf of leaves){let g=groupByK.get(leaf.K);
   if(!g||g.cost+leaf.nodes>24000||g.rows.length>=40){g={id:groups.length,K:leaf.K,cost:0,rows:[]};groups.push(g);groupByK.set(leaf.K,g)}
   leaf.group=g.id;leaf.pos=g.rows.length;g.cost+=leaf.nodes;g.rows.push('('+[leaf.r,prefix(leaf.fs),leaf.p,bound(leaf.z)].join(',')+')');
 }
 const defs=[],lemmas=[],cuts=[];for(const group of groups){
   const id=group.id;defs.push('private abbrev blocks'+id+' : List Block :=\n  ['+group.rows.join(', ')+']\n\nprivate theorem group'+id+' : BlocksClosed CaseBound blocks'+id+' :=\n  blocksF9_sound (K := '+group.K+') (lg := 16) (by decide +kernel)');
 }
 function term(t,fs,r,p,z,depth=0){
  if(t.kind==='leaf')return '(useBlock group'+t.group+' '+t.pos+')';
  if(t.kind==='nondeficient')return '(rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient (by decide) (by decide +kernel)))';
  let expr;if(t.kind==='interval')expr='(joinRanges '+t.mid+' '+term(t.left,fs,r,p,t.mid,depth+1)+' '+term(t.right,fs,r,t.mid,z,depth+1)+')';
  else {let next='(endExponents (by decide) (by decide +kernel))';for(let i=t.cases.length-1;i>=0;i--)next='(countExponent '+term(t.cases[i],[...fs,[p,i+1]],r-1,p+2,B,depth+1)+' '+next+')';expr='(primeRange (by decide) '+next+')'}
  if(expr.length<=1300||depth===0)return expr;
  const nm='subrange'+cuts.length;cuts.push('private theorem '+nm+' : CaseRange '+prefix(fs)+' '+p+' '+bound(z)+' '+r+' :=\n  '+expr);return nm;
 }
 for(let i=0;i<all.length;i++){const fs=[[3,i+1]];const expr=term(all[i],fs,8,5,B);lemmas.push('private theorem threeOrder'+(i+1)+' : CaseRange '+prefix(fs)+' 5 CaseBound 8 :=\n  '+expr)}
 let base=original.substring(0,original.indexOf('private abbrev CaseRange :='));
 base=base.replace(/^import OMAReductions\.[^\n]+/,'import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1');
 const rootAt=base.indexOf('theorem k10_root {n'),root=base.slice(rootAt).replace('k10_root','k9_root').replace('card = 10','card = 9').replace('5 (10 ^ 21) 9','5 (10 ^ 21) 8').replace('L.length = 9','L.length = 8');
 base=base.slice(0,rootAt)+root;base=base.replace('replace the exponent-two certificates with\nnew exhaustive exponent-one certificates and the direct registered adapter.','adapt the original root wrapper to nine prime factors and supply\nnew exhaustive arithmetic certificates. The numerical census is recorded at\n011f24bea117a5cb4ecb1ddd4dabb5e111997207.');
 base=base.replace('Erdős 470, ten distinct prime factors, exact 3-adic valuation one.','Erdős 470, nine distinct prime factors, all positive valuations of three.').replace('coverage lemmas, and k10_root below are by','coverage lemmas, and the original k10_root adapter are by').replace('The canonical parent reduction is credited to @joe-salamy.','The target is H4 of the registered R1.H1.R2.H3.R1 reduction.').replace('Ten prime factors, three divides n: from a closed search root for the exact exponent of three','Nine prime factors, three divides n: from a closed search root for the exact exponent of three');
 const hdr='private theorem nextThree {E : ℕ}\n    (here : CaseRange [(3,E)] 5 CaseBound 8)\n    (tail : ∀ e, E+1 ≤ e → CaseRange [(3,e)] 5 CaseBound 8) :\n    ∀ e, E ≤ e → CaseRange [(3,e)] 5 CaseBound 8 :=\n  rangeClosed_exp_cons (fs := []) (p := 3) (E := E) (P := 5) (stop := CaseBound) (r := 8) here tail';
 let q='(rangeClosed_exp_of_size (fs := []) (p := 3) (E := 27) (P := 5) (stop := CaseBound) (r := 8) (by decide) (by decide +kernel))';
 for(let e=26;e>=1;e--)q='(nextThree threeOrder'+e+' '+q+')';
 const tail='private theorem allNine : ∀ e, 1 ≤ e → CaseRange [(3,e)] 5 CaseBound 8 :=\n  '+q+'\n\nend OddWeirdSubproblems\n\nopen OddWeirdSubproblems\n\ntheorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H4 := by\n  intro n hn ho ha hprim hthree hcard\n  apply k9_root hn ho ha hprim hcard hthree\n  obtain ⟨rest, shape, _⟩ := primeCoordinates_three ho hthree\n  have mem : (3, n.factorization 3) ∈ primeCoordinates n := by rw [shape]; exact List.mem_cons_self\n  exact allNine _ (primeCoordinates_prime_pos mem).2\n';
 const candidate=[base,adapter,...prefixes,...defs,...cuts,...lemmas,hdr,tail].join('\n\n');
 return {candidate,stats:{leaves:leaves.length,nodes:leaves.reduce((s,t)=>s+t.nodes,0),prefixes:prefixes.length,groups:groups.length,subranges:cuts.length,threeOrders:all.length,maxArithmeticGroup:Math.max(...groups.map(x=>x.cost)),maxLeaf:Math.max(...leaves.map(x=>x.nodes))}};
}
module.exports = {buildCandidate};
