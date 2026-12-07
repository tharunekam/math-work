import {decode} from "../compact-spoke-resultants/words.mjs";
import {modulus} from "../compact-spoke-resultants/emit-page.mjs";
import {make} from "../internal-hit-extremizers/emit.mjs";
export function selectTables(banks, two, three) {
 const records={}, orderData={};
 for(const b of banks){const m=b.m,L=m+(m>>1);orderData[m]??=Array.from({length:L*L},()=>[]);const all=decode(b);
  for(let q=0;q<all.length;q++){const k=all[q],j=k.anchor[1],a=k.anchor[2],key="r"+m+"_"+b.p+"_"+j+"_"+a+"_"+(k.siteID+4);
   if(records[key])throw Error("duplicate physical certificate key");
   const value={prime:b.p,root:b.u,site:k.siteID,term:key,file:"CompactRow"+m+"_"+b.p+"_"+(8*Math.floor(q/8))};
   records[key]=value;orderData[m][j*L+a].push(value);
  }
 }
 function select(m,lim,options){
  const groups=orderData[m],L=m+(m>>1);if(!groups||groups.length!==L*L)throw Error("incomplete anchor bank");
  return groups.map(g=>{
   if(!g.length)throw Error("missing initial row");
   const stop=g.find(x=>x.site<0);if(stop)return {immediate:stop};
   const map=new Map(g.map(x=>[x.site,x])),small=options.filter(s=>s.length&&s.every(i=>map.has(i))).sort((a,b)=>a.length-b.length)[0];
   const sites=small||[...map.keys()].sort((a,b)=>a-b).slice(0,lim+1);
   if(!small&&sites.length<=lim)throw Error("uncovered short support "+m+","+lim+" at "+g[0].term);
   if(new Set(sites).size!==sites.length||sites.some(x=>x>=m))throw Error("unlawful support");
   return {sites:sites.map(i=>map.get(i)),large:!small};
  });
 }
 const result=[];for(const [family,grid] of [[2,two],[4,three]])for(const [m,shapes]of Object.entries(grid))result.push({m:Number(m),family,rows:select(Number(m),family,shapes)});
 return result;
}
export function emitSupport(table,j) {
 const {m,family,rows}=table,L=m+(m>>1),mod=JSON.stringify(modulus(m)),scope=family===2?"TwoMissingOrders":"FourMissingGrid";
 const cut=rows.slice(j*L,(j+1)*L),flat=cut.flatMap(x=>x.immediate?[x.immediate]:x.sites),imports=[...new Set(flat.map(x=>x.file))].sort();
 const root="SpokeCovered"+family+"_"+m+"_"+j,header="import SpokeHoleCounting\nimport CompactSpokeFields\n"+imports.map(x=>"import "+x).join("\n")+"\n\nnamespace Erdos132."+root+"\nopen SpokeHoleCover CompactSpokePages CompactSpokeFields\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\n";
 const cell=(v,t)=>"⟨"+v.term+",rfl,"+v.prime+","+v.root+",prime"+v.prime+",root"+m+"_"+v.prime+","+v.term+"_checked⟩";
 let s=header+"theorem cells (k:Fin "+L+") : cover "+m+" "+mod+" "+family+" ("+scope+".vulnerable "+m+") "+j+" k.val := by\n  fin_cases k\n";
 for(const row of cut){
   if(row.immediate){s+="  · exact Or.inl "+cell(row.immediate,null)+"\n";continue;}
   const support=row.sites.map(x=>x.site);
   s+="  · refine Or.inr ⟨"+JSON.stringify(support)+",by decide,by decide,?_⟩\n    intro t mem\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem\n";
   if(support.length===1)s+="    subst t\n    exact ⟨by decide,"+cell(row.sites[0],support[0])+"⟩\n";
   else{s+="    rcases mem with "+support.map(_=>"rfl").join("|")+"\n";for(const g of row.sites)s+="    · exact ⟨by decide,"+cell(g,g.site)+"⟩\n";}
 }
 s+="\nend Erdos132."+root+"\n#print axioms Erdos132."+root+".cells\n";return [root,s];
}
export function emitOrder(table){
 const {m,family}=table,L=m+(m>>1),mod=JSON.stringify(modulus(m)),scope=family===2?"TwoMissingOrders":"FourMissingGrid",stem="SpokeCovered"+family+"_"+m;
 let s=Array.from({length:L},(_,j)=>"import "+stem+"_"+j).join("\n")+"\n\nnamespace Erdos132."+stem+"\nopen SpokeHoleCover\nset_option maxHeartbeats 0\n\n";
 s+="theorem all (j k:Fin "+L+") : cover "+m+" "+mod+" "+family+" ("+scope+".vulnerable "+m+") j.val k.val := by\n  fin_cases j\n";
 for(let j=0;j<L;j++)s+="  · exact "+stem+"_"+j+".cells k\n";
 return [stem,s+"\nend Erdos132."+stem+"\n#print axioms Erdos132."+stem+".all\n"];
}
export function emitFields(banks) {
 const orders=[...new Set(banks.map(b=>b.m))].sort((x,y)=>x-y);
 const primes=[...new Set(banks.map(b=>b.p))].sort((x,y)=>x-y);
 let s="import CircleSpokeOrders\nimport IntegerPolynomialTape\n\nnamespace Erdos132.CompactSpokeFields\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\n";
 for(const m of orders) {
   const all=make(m,1,2,[[0,1],[1,2]]);
   const raw=all.slice(all.indexOf("private theorem relation "),all.indexOf("theorem witness ")).replace("theorem relation ","theorem raw"+m+" ");
   if(!raw.startsWith("private theorem raw"+m))throw Error("missing cyclotomic identity "+m);
   s+=raw+"theorem modulus"+m+" {z : ℂ} (prim : IsPrimitiveRoot z "+m+") : IntegerPolynomialTape.val z "+JSON.stringify(modulus(m))+"=0 := by\n  have h:=raw"+m+" prim\n  simp [IntegerPolynomialTape.val]\n  linear_combination h\n\n";
 }
 for(const p of primes)s+="theorem prime"+p+" : Nat.Prime "+p+" := by decide +kernel\n";
 for(const {m,p,u} of banks)s+="theorem root"+m+"_"+p+" : IsPrimitiveRoot ("+u+" : ZMod "+p+") "+m+" :=\n  (CircleSpokeOrders.reflects ⟨"+m+","+p+","+u+",0⟩ (by decide +kernel)).2.2.2\n";
 s+="\nend Erdos132.CompactSpokeFields\n";
 for(const m of orders)s+="#print axioms Erdos132.CompactSpokeFields.modulus"+m+"\n";
 for(const {m,p} of banks)s+="#print axioms Erdos132.CompactSpokeFields.root"+m+"_"+p+"\n";
 return ["CompactSpokeFields",s];
}
export function emitPhysical(row) {
 const {m,family}=row,k=family===2?2:3,stem="SpokeCovered"+family+"_"+m,name=stem+"Physical";
 const mod=JSON.stringify(modulus(m)),th=family===2?"two_order":"three_order";
 const bind=(m===11?"ElevenSharpInternal":"AllExactPolygonObservers");
 let s="import "+stem+"\nimport "+bind+"\n\nnamespace Erdos132."+name+"\nopen ObserverHoleNormalization\nset_option maxHeartbeats 0\n\n";
 s+="theorem lower {z w p : ℂ} (prim : IsPrimitiveRoot z "+m+") (wu : ‖w‖=1) (away : w^(2*"+m+")≠1)\n    (nc : p≠0) (oc : ‖p‖≠1) : "+k+"≤(newLengths "+m+" z w p).card := by\n";
 s+="  apply SpokeHoleCounting."+th+" (by decide) (by decide) prim wu away nc oc "+mod+" (fun _ h=>CompactSpokeFields.modulus"+m+" h)\n";
 s+="  · intro j hj k hk\n    exact "+stem+".all ⟨j,hj⟩ ⟨k,hk⟩\n";
 s+="  · intro q qn qo\n    exact ((ExactInternalIntegration.exact"+m+" prim).2.2.2 q qn qo).trans (by decide)\n\nend Erdos132."+name+"\n#print axioms Erdos132."+name+".lower\n";
 return [name,s];
}
export function emitAggregate(tables) {
 const name="FiniteExceptionalSpokeLengths";
 let s=tables.map(t=>"import SpokeCovered"+t.family+"_"+t.m+"Physical").join("\n")+"\n\nnamespace Erdos132."+name+"\nopen ObserverHoleNormalization\n\n";
 for(const [family,k,scope]of [[2,2,"TwoMissingOrders"],[4,3,"FourMissingGrid"]]){
   const ms=tables.filter(t=>t.family===family).map(t=>t.m);
   s+="theorem lower"+k+" {m : ℕ} (order : m∈"+scope+".orders) {z w p : ℂ} (prim : IsPrimitiveRoot z m) (wu : ‖w‖=1)\n    (away : w^(2*m)≠1) (nc : p≠0) (oc : ‖p‖≠1) : "+k+"≤(newLengths m z w p).card := by\n";
   s+="  simp only ["+scope+".orders,List.mem_cons,List.not_mem_nil,or_false] at order\n  rcases order with "+ms.map(_=>"rfl").join("|")+"\n";
   for(const m of ms)s+="  · exact SpokeCovered"+family+"_"+m+"Physical.lower prim wu away nc oc\n";
 }
 return [name,s+"\nend Erdos132."+name+"\n#print axioms Erdos132."+name+".lower2\n#print axioms Erdos132."+name+".lower3\n"];
}
export function modules(banks,shapes) {
 const tables=selectTables(banks,...shapes);
 const files=[emitFields(banks)];
 for(const row of tables) {
  const range=row.m+Math.floor(row.m/2);
  for(let j=0;j<range;j++) files.push(emitSupport(row,j));
  files.push(emitOrder(row),emitPhysical(row));
 }
 files.push(emitAggregate(tables));
 return files;
}
