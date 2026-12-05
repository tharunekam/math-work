export function necessaryNativeProducts(g,physical,parentFragments,supports,options,nonshort,api){
 const cases=[],combination=[];
 function visit(i,previous,models,obstruction){
  if(i<supports.length){
   for(const h of options[i]){
    combination.push([h.support,h.id]);
    if(obstruction){visit(i+1,previous,models,obstruction);}
    else {const bad=api.explainGeometry(previous,models,h,nonshort);
     if(bad){visit(i+1,previous,models,{kind:'native geometry',witness:bad});}
     else {const D=new Int16Array(previous.D);for(const[d,t]of h.cells){if(D[d]>=0&&D[d]!==t)throw Error('two individually compatible hosts prescribe different signs');D[d]=D[g.opp[d]]=t;}
      const chosen=[...models,h];visit(i+1,{...previous,D,hosts:chosen},chosen,null);}
    }
    combination.pop();
   }return;
  }
  const row={choices:combination.slice()};
  if(obstruction){cases.push({...row,...obstruction});return;}
  const over=api.overflow(previous,parentFragments);if(over){cases.push({...row,kind:'inherited capacity',witness:over});return;}
  const tr=api.triangles(previous);if(tr.witnesses.length){cases.push({...row,kind:'signed triangle',witness:tr.witnesses[0]});return;}
  const st=api.saturate(previous,physical);if(st.conflict){cases.push({...row,kind:'physical contradiction',witness:st.conflict});return;}
  cases.push({...row,kind:'bounded unresolved',physical_sha256:api.hash(st.slots),new_positives:st.newPositive,new_exteriors:st.newExterior});
 }
 visit(0,g,g.hosts.slice(),null);
 const expected=options.reduce((n,r)=>n*r.length,1);
 if(expected!==cases.length)throw Error('incorrect product coverage');
 return{condition:g.hosts.map(h=>[h.support,h.id]),required_supports:supports,signed_option_ids:options.map(rr=>rr.map(h=>h.id)),expected,cases,unresolved:cases.filter(q=>q.kind==='bounded unresolved').map(q=>q.choices)};
}
