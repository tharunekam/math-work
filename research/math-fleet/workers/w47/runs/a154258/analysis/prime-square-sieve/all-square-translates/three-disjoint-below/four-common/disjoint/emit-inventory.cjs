function emit(roots,earlier,orders) {
 const files={},by=new Map,ns='A154258.FourSetSeparation.Inventory',done=new Map();
 const head=mods=>[...new Set(['FourSetWitness',...mods])].map(n=>'import '+n).join('\n')+'\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace '+ns+'\nopen A154258.AdjacentEight\n\n';
 const tail='\nend '+ns+'\n', ps=orders.slice().sort((a,b)=>a[0]-b[0]);
 for(let i=0;i<ps.length;i+=80){const mod='FourProofP'+String(i/80).padStart(3,'0'),imports=new Set(),ls=[];
  for(const [n,g,qs] of ps.slice(i,i+80)){for(const q of qs){if(!by.has(q))throw Error('prime order');if(by.get(q)!==mod)imports.add(by.get(q))}by.set(n,mod);
   if(!g)ls.push('theorem p'+n+' : Nat.Prime '+n+' := by decide +kernel');
   else ls.push('theorem p'+n+' : Nat.Prime '+n+' :=\n  prime_packet (g:='+g+') (width:='+(n.toString(2).length+1)+') (qs:=['+qs+'])\n    ⟨'+qs.map(q=>'p'+q).concat(['True.intro']).join(',')+'⟩ (by decide +kernel)')}
  files[mod+'.lean']=head(imports)+ls.join('\n\n')+'\n'+tail
 }
 for(const [m,ws] of roots){const n='FourPositive'+m,mods=new Set([by.get(m),...ws.map(w=>by.get(w[3]))]),ls=['theorem positive'+m+' : Nat.Prime '+m+' ∧ FourNonempty '+m+' := by','  refine ⟨p'+m+',?_⟩','  intro k','  fin_cases k'];
  for(const [k,i,j,p] of ws)ls.push('  · exact ⟨'+p+',positive '+i+' '+j+' p'+p+' (by decide +kernel)⟩');
  files[n+'.lean']=head(mods)+ls.join('\n')+'\n\n#print axioms positive'+m+'\n'+tail
 }
 function divisor(n){for(let a=2;a*a<=n;a++)if(n%a===0)return a;throw Error('unreported prime '+n)}
 const pieces=[];
 for(let i=0;i<earlier.length;i+=12){const mod='EarlierRoots'+String(i/12).padStart(3,'0'),imp=new Set,ls=[];
  for(let j=i;j<Math.min(i+12,earlier.length);j++){
    const [m,p,a,b]=earlier[j],next=earlier[j+1]?.[0]??3257;imp.add(by.get(p));
    ls.push('private theorem counter'+m+' : ¬NoShared '+m+' :=\n  overlap (k:='+a[0]+') (l:='+b[0]+') (by decide +kernel)\n    (positive '+a[1]+' '+a[2]+' p'+p+' (by decide +kernel))\n    (positive '+b[1]+' '+b[2]+' p'+p+' (by decide +kernel))');
    const ds=[];for(let a=m+1;a<next;a++)ds.push(divisor(a));
    ls.push('theorem span'+m+' {m : ℕ} (lo : '+m+' ≤ m) (hi : m < '+next+') (prime : Nat.Prime m) : ¬NoShared m := by\n  by_cases same : m = '+m+'\n  · simpa only [same] using counter'+m+'\n  · '+(ds.length?'exact False.elim (no_prime_in_gap (start:='+(m+1)+') (ds:=['+ds+']) (by decide +kernel) (by omega) hi prime)':'omega'));
    pieces.push([m,next])
  }files[mod+'.lean']=head(imp)+ls.join('\n\n')+'\n'+tail
 }
 const joins=[],allmods=Object.keys(files).filter(x=>x.startsWith('EarlierRoots')).map(n=>n.slice(0,-5));
 function combine(i,j){if(i===j)return 'span'+pieces[i][0];const k=(i+j)>>1,l=combine(i,k),r=combine(k+1,j),a=pieces[i][0],z=pieces[j][1],cut=pieces[k][1],n='join'+a+'To'+z;
  joins.push('private theorem '+n+' {m : ℕ} (lo : '+a+' ≤ m) (hi : m < '+z+') (prime : Nat.Prime m) : ¬NoShared m := by\n  by_cases first : m < '+cut+'\n  · exact '+l+' lo first prime\n  · exact '+r+' (by omega) hi prime');return n}
 const root=combine(0,pieces.length-1);
 const end='theorem first_prime_root : Nat.Prime 3257 ∧ FourNonempty 3257 ∧ NoShared 3257 ∧\n    ∀ m : ℕ, 17 ≤ m → m < 3257 → Nat.Prime m → ¬NoShared m :=\n  ⟨positive3257.1,positive3257.2,Separate3257.disjoint,fun _ a b c => '+root+' a b c⟩\n\n#print axioms first_prime_root\n';
 files['FirstFourDisjoint.lean']=head([...allmods,'FourPositive3257','Separate3257'])+joins.join('\n\n')+'\n\n'+end+tail;
 return files
}
module.exports={emit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const [a,b,c,out]=process.argv.slice(2);const load=f=>JSON.parse(fs.readFileSync(f,'utf8'));const files=emit(load(a),load(b),load(c));fs.mkdirSync(out,{recursive:true});for(const [n,s] of Object.entries(files))fs.writeFileSync(path.join(out,n),s)}
