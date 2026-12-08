function emit(input){
 const F=[0,1],hs=[2,3,11,27];while(F.at(-1)<=1000000**2+27)F.push(F.at(-1)+F.at(-2));
 const files={},names=[],metadata=[];
 for(const {m,all_proper_divisors} of input){const C=m*m,owners=new Map,factors=new Map(all_proper_divisors);
  for(let k=0;k<4;k++)for(let i=2;F[i]<=C+hs[k];i++)for(let j=2;F[i]+F[j]**2<=C+hs[k];j++){
   const p=C+hs[k]-F[i]-F[j]**2;if(p<3||p%2!==1||!(F[i]%2||F[j]%2))continue;
   if(owners.has(p)&&owners.get(p)!==k){const d=factors.get(C-p);if(!d||d>=p||p%d)throw Error("proper factor");owners.set(p,d+4)}else owners.set(p,k)
  }
  const entries=[...owners].sort((a,b)=>a[0]-b[0]),runs=[];for(const [p,k] of entries)if(!runs.length||runs.at(-1)[1]!==k)runs.push([p,k]);
  function bsearch(i,j){if(i===j)return String(runs[i][1]);const cut=(i+j+1)>>1;return '(if p < '+runs[cut][0]+' then '+bsearch(i,cut-1)+' else '+bsearch(cut,j)+')'}
  const name='Separate'+m;names.push(name);metadata.push({m,odd_candidates:entries.length,decision_intervals:runs.length,proper_factors:factors.size});
  let out='import FourSetSeparation\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace A154258.FourSetSeparation.'+name+'\n\n';
  out+='private def tag (p : ℕ) : ℕ := '+bsearch(0,runs.length-1)+'\n\n';
  for(let k=0;k<4;k++)out+='private theorem part'+k+' : ∀ i : Fin 60, ∀ j : Fin 31, row '+m+' tag '+k+' i.val j.val := by decide +kernel\n\n';
  out+='theorem disjoint : NoShared '+m+' := by\n  apply no_shared_of_rows (by decide +kernel) tag\n  intro k\n  fin_cases k\n'+[0,1,2,3].map(k=>'  · exact part'+k).join('\n')+'\n\n#print axioms disjoint\nend A154258.FourSetSeparation.'+name+'\n';
  files[name+'.lean']=out
 }
 return {files,names,metadata}
}
module.exports={emit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const [input,out]=process.argv.slice(2);const result=emit(JSON.parse(fs.readFileSync(input,'utf8')));fs.mkdirSync(out,{recursive:true});for(const [name,src] of Object.entries(result.files))fs.writeFileSync(path.join(out,name),src)}
