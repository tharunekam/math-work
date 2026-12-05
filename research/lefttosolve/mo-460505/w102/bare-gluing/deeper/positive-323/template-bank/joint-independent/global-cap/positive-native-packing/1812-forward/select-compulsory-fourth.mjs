export function surveyConstructiveFourth(g,rows,forbidden,original,blocked,tryCount=3) {
 const geom=rows.map((rr,s)=>({s,models:blocked.has(s)?[]:rr.filter(r=>!explainNativeGeometry(g,g.hosts,r,forbidden))})).filter(q=>!blocked.has(q.s)).sort((a,b)=>a.models.length-b.models.length||a.s-b.s);
 let F=makeSeedFragments(g,original,5).hulls;for(let k=0;k<5;k++){const z=growMandatoryFragments(g,F);if(z.witness)throw Error('third option already rejected by dense catalogue');F=z.refined;if(!z.stats.added_points)break;}
 const trials=[];
 for(const {s,models}of geom.slice(0,tryCount)){const evidence=[],unresolved=[];
  for(const m of models){const ga=attachPackingGeometry(g,g.hosts,m,forbidden);if(!ga)throw Error('geometry disagreement');const w=previousMandatoryOverflow(ga.geometry,F);if(w){evidence.push([m.id,'28',w.index,w.joins]);continue;}
   const tr=exhaustClosedTriangles(ga.geometry);if(tr.witnesses.length){evidence.push([m.id,'triangle',tr.witnesses[0]]);continue;}
   const co=checkFixedVectorCosets(ga.geometry,F);if(co.conflict){evidence.push([m.id,'coset',co.conflict]);continue;}unresolved.push(m.id);
  }
  trials.push({support:s,geometrically_viable:models.map(m=>m.id),rejected:evidence,unresolved});if(!unresolved.length)break;
 }
 return {trials,excluded:trials.some(x=>!x.unresolved.length)};
}
