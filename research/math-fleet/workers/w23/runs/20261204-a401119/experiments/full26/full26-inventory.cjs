// node full26-inventory.cjs <norm26-results.json> <sparse26-weight4-results.json> <output-directory>
"use strict";
const fs=require("node:fs"),path=require("node:path");
function full26ClassInventory(screen,known,sparseRows){
 const n=26,m=13,q=8192,M=q*q-1,properOrder=q-1;
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
 function inverse(a){let t=0,u=1,r=M,s=a;while(s){const k=Math.floor(r/s);[t,u]=[u,t-k*u];[r,s]=[s,r-k*s];}if(r!==1)throw Error("nonunit");return(t%M+M)%M;}
 function frobMin(d){let best=d,x=d;for(let k=1;k<n;k++){x=2*x%M;if(x<best)best=x;}return best;}
 function isFrobMin(d){let x=d;for(let k=1;k<n;k++){x=2*x%M;if(x<d)return false;}return true;}
 function normIndex(d){let x=d;for(let k=0;k<n;k++){if(x%(q+1)===1)return(x-1)/(q+1);x=2*x%M;}return null;}
 const pass=[...new Set(screen.passes.flatMap(r=>r.members))].sort((a,b)=>a-b);
 const standardSet=new Set(known.standard_orbits.map(r=>r.representative));
 const sparseSet=new Set(sparseRows.filter(r=>r.witness).map(r=>Math.min(frobMin(r.exponent),frobMin(inverse(r.exponent)))));
 const rows=[];let units=0,frobClasses=0;
 for(const r of pass)for(let k=0;k<q+1;k++){
  const d=r+properOrder*k;if(d%3===0||d%2731===0)continue;units++;
  if(!isFrobMin(d))continue;frobClasses++;
  const invRep=frobMin(inverse(d));if(d>invRep)continue;
  const ni=normIndex(d),nj=normIndex(invRep);
  let status="REMAINING_AFTER_ARCHIVED_CERTIFICATES";
  if(standardSet.has(d)||standardSet.has(invRep))status="KNOWN_STANDARD_FAMILY";
  else if(ni!==null||nj!==null)status="ARCHIVED_NORM26_WITNESS";
  else if(sparseSet.has(d))status="ARCHIVED_SIGNED_WEIGHT4_WITNESS";
  rows.push({representative:d,inverse_representative:invRep,unit_exponents:d===invRep?n:2*n,status,norm_index:ni??nj});
 }
 rows.sort((a,b)=>a.representative-b.representative);
 const counts={};for(const r of rows)counts[r.status]=(counts[r.status]||0)+1;
 const fixed=rows.filter(r=>r.representative===r.inverse_representative);
 if(rows.reduce((s,r)=>s+r.unit_exponents,0)!==units)throw Error("coverage mismatch");
 if(frobClasses!==units/n||rows.length!==(frobClasses+fixed.length)/2)throw Error("orbit count mismatch");
 return {dimension:n,modulus:M,modulus_factorization:[3,2731,8191],subfield_dimension:m,subfield_pass_exponents:pass.length,unit_exponents_after_GF13:units,frobenius_classes:frobClasses,frobenius_inverse_classes:rows.length,self_inverse_frobenius_classes:fixed,known_standard_frobenius_orbits:standardSet.size,classes_after_known:rows.length-(counts.KNOWN_STANDARD_FAMILY||0),counts,rows};
}
const [, , normPath, sparsePath, outDir]=process.argv;
if(!normPath||!sparsePath||!outDir)throw Error("expected two prior results paths and output directory");
const prior=JSON.parse(fs.readFileSync(normPath,"utf8")),sparse=JSON.parse(fs.readFileSync(sparsePath,"utf8"));
const report=full26ClassInventory(prior.subfield_screen,prior.norm_subfield_filter,sparse.rows);
const representatives=report.rows.filter(r=>r.status==="REMAINING_AFTER_ARCHIVED_CERTIFICATES").map(r=>r.representative);
if(representatives.length!==39359)throw Error("unexpected candidate-count regression");
delete report.rows;report.remaining_rep_file="full26-candidates.txt";
report.provenance={"statement_commit":"1628738516e1604b29f22905af0a2a9a092fb75c","statement_blob":"31bd532a378d07d1900cf213d0fac125832db78f","norm26_commit":"9786edbae635c4aad093e0ec3befca1d6bf066cc","norm26_result_blob":"1c97170acc21b59b72f3662d30ba6d18bce7d54f","sparse26_result_blob":"cebef296289efabb2b1f664e34384c0feb7dcd53"};
report.interpretation="This is a candidate inventory only. Known-family positive cases are not certified by this inventory. A six-input collision rules out an exponent; lack of such a witness in a bounded sample has no positive meaning.";
fs.writeFileSync(path.join(outDir,"full26-candidates.txt"),representatives.join("\n")+"\n");
fs.writeFileSync(path.join(outDir,"full26-inventory.json"),JSON.stringify(report,null,2)+"\n");
