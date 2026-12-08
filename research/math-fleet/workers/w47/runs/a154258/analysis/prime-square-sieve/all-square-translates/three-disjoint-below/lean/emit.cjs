function emit(raw, mode){
 const F=[0,1];while(F.at(-1)<=raw.high**2)F.push(F.at(-1)+F.at(-2));
 const name=mode==='pilot'?'TriplePilot':mode==='first'?'TripleFirst':'TripleFull', ns='A154258.AllSquareTriples.'+name;
 const rr=mode==='all'?raw.rows:raw.rows.slice(0,1);
 const roots=rr.map(([m,ws])=>[m,mode==='pilot'?ws.slice(0,1):ws]);
 const dict=new Map(raw.certificates.map(q=>[q[0],q])),needed=new Set(),moduleOf=new Map(),files={};
 function include(n){if(needed.has(n))return;const q=dict.get(n);if(!q)throw Error('prime '+n);q[2].forEach(include);needed.add(n)}
 const residual=(m,h,s,t)=>m*m+h-F[s]-F[t]**2;
 for(const [m,rs] of roots)for(const [h,...xy] of rs)for(const [s,t] of xy)include(residual(m,h,s,t));
 const header=imports=>[...new Set(['AllSquareTriples',...imports])].map(k=>'import '+k).join('\n')+
  '\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace '+ns+'\nopen A154258.AdjacentEight\n\n';
 const close='\nend '+ns+'\n';
 const packet=qs=>qs.length?'⟨'+qs.map(q=>'p'+q).concat(['True.intro']).join(',')+'⟩':'True.intro';
 const pp=[...needed].sort((a,b)=>a-b);
 for(let i=0;i<pp.length;i+=96){const mod=name+'P'+String(i/96).padStart(3,'0'),imp=new Set,ls=[];
   for(const n of pp.slice(i,i+96)){const [,g,qs]=dict.get(n);for(const q of qs){const src=moduleOf.get(q);if(!src)throw Error('dependency '+q);if(src!==mod)imp.add(src)}moduleOf.set(n,mod);
    if(!g)ls.push('theorem p'+n+' : Nat.Prime '+n+' := by decide +kernel');
    else ls.push('theorem p'+n+' : Nat.Prime '+n+' :=\n  prime_packet (g:='+g+') (width:='+(n.toString(2).length+1)+') (qs:=['+qs+'])\n    '+packet(qs)+' (by decide +kernel)')}
  files[mod+'.lean']=header(imp)+ls.join('\n\n')+'\n'+close}
 const aggregate=[];
 for(const [m,rs] of roots){const rowMods=[];
  for(let i=0;i<rs.length;i+=24){const mod=name+'M'+m+'B'+String(i/24).padStart(3,'0'),imp=new Set(),ls=[];
   for(const [h,...xy] of rs.slice(i,i+24)){const ps=xy.map(([s,t])=>residual(m,h,s,t));ps.forEach(p=>imp.add(moduleOf.get(p)));
    const es=xy.map(([s,t],j)=>'⟨'+[h,s,t,ps[j]].join(',')+'⟩').join(' ');
    ls.push('theorem at'+m+'H'+h+' : ThreeAt '+m+' '+h+' :=\n  of_triple '+es+' (by decide +kernel)'+ps.map(p=>' p'+p).join('')+'\n    (by decide +kernel) (by decide +kernel)')}
   files[mod+'.lean']=header(imp)+ls.join('\n\n')+'\n'+close;rowMods.push(mod)}
  if(mode==='pilot'){const h=rs[0][0];files[name+'Complete.lean']=header(rowMods)+'theorem checked_row : ThreeAt '+m+' '+h+' := at'+m+'H'+h+'\n\n#print axioms checked_row\n'+close;continue}
  const hs=rs.map(row=>row[0]),mod=name+'Root'+m;
  files[mod+'.lean']=header(rowMods)+'theorem all'+m+' : AllOriginal '+m+' :=\n  of_table (by decide +kernel) ['+hs.join(',')+']\n    ⟨'+hs.map(h=>'at'+m+'H'+h).concat(['True.intro']).join(',')+'⟩\n    (by decide +kernel)\n\n#print axioms all'+m+'\n'+close;aggregate.push(mod)}
 if(mode==='first'){files[name+'Complete.lean']=header(aggregate)+'theorem complete : AllOriginal '+roots[0][0]+' := all'+roots[0][0]+'\n\n#print axioms complete\n'+close}
 if(mode==='all'){
  const map=new Map(roots),ls=['theorem complete {m : ℕ} (lo : '+raw.low+' ≤ m) (hi : m ≤ '+raw.high+') (prime : Nat.Prime m) : AllOriginal m := by'];
  for(let m=raw.low;m<=raw.high;m++){if(map.has(m)){ls.push('  by_cases same : m = '+m,'  · simpa only [same] using all'+m);continue}
   let d=2;while(d*d<=m&&m%d)d++;if(d*d>m)throw Error('missed prime root');
   ls.push('  have exclude'+m+' : m ≠ '+m+' := by','    intro hm','    have bad : ¬Nat.Prime '+m+' := by','      intro hp','      rcases hp.eq_one_or_self_of_dvd '+d+' (by decide +kernel) with one | all <;> omega','    exact bad (hm ▸ prime)')}
  ls.push('  omega','','#print axioms complete');files[name+'Complete.lean']=header(aggregate)+ls.join('\n')+'\n'+close
 }
 return {files,endpoint:name+'Complete',decls:needed.size,roots:roots.length,inputs:roots.reduce((v,r)=>v+r[1].length,0)}
}
module.exports={emit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const [input,mode,out]=process.argv.slice(2);const r=emit(JSON.parse(fs.readFileSync(input,'utf8')),mode);fs.mkdirSync(out,{recursive:true});for(const [f,v] of Object.entries(r.files))fs.writeFileSync(path.join(out,f),v);console.log(r.endpoint,r.decls,r.roots,r.inputs)}
