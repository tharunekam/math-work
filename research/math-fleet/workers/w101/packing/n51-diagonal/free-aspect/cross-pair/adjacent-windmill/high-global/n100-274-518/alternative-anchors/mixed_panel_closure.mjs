/** Exact closure under slicing and the rectangular five-region windmill.
 * Width and height are capped by the ultimate outer square. On every
 * iteration the old panel IDs persist and all constructor references
 * point backward. When the output stabilizes it is the least fixed point. */
function mixedPanelClosure(entries, target, cap, slice, wind, {panelBudget=15000,roundBudget=12}={}) {
  let previous=0, state=slice(entries,cap,panelBudget),stages=[];
  function found(){return state.rows.findIndex(p=>p[0]===cap&&p[1]===cap&&p[2]===target);}
  function winner(i) {
    const keep=[],ids=new Map();
    function gather(j){if(ids.has(j))return ids.get(j);
      const [a,b,m,origin]=state.rows[j];let ref=origin;
      if(origin[0]==='slice')ref=['slice',gather(origin[1]),gather(origin[2]),...origin.slice(3)];
      if(origin[0]==='windmill')ref=['windmill',{...origin[1],donors:origin[1].donors.map(gather)}];
      ids.set(j,keep.length);keep.push([a,b,m,ref]);return keep.length-1;}
    return {winner:gather(i),panels:keep};
  }
  stages.push({sliced:state.rows.length,complete:state.complete});
  for(let round=1;round<=roundBudget;round++) {
    const i=found();if(i>=0)return {status:'witness',stages,witness:winner(i)};
    if(!state.complete)return {status:'panel-cap',stages};
    const w=wind(state.rows,cap,previous);
    if(!w.rows.length){stages.push({round,newWindmills:0,stats:w.stats});
      return {status:'fixed-point',stages};}
    previous=state.rows.length;
    const added=w.rows.map(([a,b,m,origin])=>[a,b,m,['windmill',origin]]);
    state=slice(state.rows.concat(added),cap,panelBudget);
    stages.push({round,newWindmills:added.length,sliced:state.rows.length,complete:state.complete,stats:w.stats});
  }
  const i=found();if(i>=0)return {status:'witness',stages,witness:winner(i)};
  return {status:'round-cap',stages};
}
export {mixedPanelClosure};