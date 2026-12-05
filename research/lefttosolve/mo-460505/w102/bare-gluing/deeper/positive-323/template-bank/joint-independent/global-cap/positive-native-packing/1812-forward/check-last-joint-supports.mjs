export function checkSimultaneousSupports(g, third, options, capForbidden, inputPhysical, fragments) {
 const cases=[];
 for(const u of options[0])for(const v of options[1])for(const w of options[2]){
  const choice=[u,v,w],labels=choice.map(x=>[x.support,x.id]),models=g.hosts.slice();
  let h=g,witness=null,kind='';
  for(const c of choice){witness=explainNativeGeometry(h,models,c,capForbidden);if(witness){kind='native geometry';break;}
   const a=attachPackingGeometry(h,models,c,capForbidden);if(!a)throw Error('signed geometry mismatch');h=a.geometry;models.push(c);
  }
  if(!witness){witness=previousMandatoryOverflow(h,fragments);if(witness)kind='inherited 28-point fragment';}
  if(!witness){const tr=exhaustClosedTriangles(h);if(tr.witnesses.length){witness=tr.witnesses[0];kind='triangle';}}
  if(!witness){witness=isolatedFragmentObstruction(h,h.D,inputPhysical,models);if(witness)kind='physical membership';}
  cases.push({choice:labels,kind:witness?kind:'bounded unresolved',witness});
 }
 return {third,cases,unresolved:cases.filter(q=>!q.witness).map(q=>q.choice)};
}
