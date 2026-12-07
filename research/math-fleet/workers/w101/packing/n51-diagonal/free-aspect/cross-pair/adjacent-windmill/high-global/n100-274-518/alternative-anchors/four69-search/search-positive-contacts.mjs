export function searchPositiveContacts(model, side, labels, engines, options = {}, previous = null) {
  const { forceCornerIncidences, compactCollapse, solveCollapsedInventory, linear, integerFarkas, replay } = engines;
  const positive = labels.map((_, i) => i);
  const pending = previous ? previous.pending.slice() : [[]];
  const records = previous ? previous.records.slice() : [];
  const initial = records.length;
  const started = Date.now();
  while (pending.length && records.length-initial < (options.nodes ?? 20) &&
      Date.now()-started < (options.milliseconds ?? 15000)) {
    const trail = pending.pop();
    const forced = forceCornerIncidences(model, trail.flatMap(choice => choice.edges));
    if (forced.status !== "consistent_corner_incidences") {
      records.push({trail, status:forced.status, forced});
      continue;
    }
    const edges = [...model.edges, ...trail.flatMap(choice => choice.edges), ...forced.derived];
    const compact = compactCollapse({...model,edges}, [], side);
    if (compact.status !== "order") {
      records.push({trail, status:compact.status, forced});
      continue;
    }
    const result = solveCollapsedInventory(compact, positive, labels, linear, integerFarkas, {
      rounds:options.rounds??24, pivotLimit:options.pivotLimit??20000, integerSteps:true, replay
    });
    if (result.status === "certified_infeasible") {
      records.push({trail, status:result.status, derived:forced.derived, result});
      continue;
    }
    if (result.status === "packing") {
      records.push({trail,status:"packing",derived:forced.derived,result});
      return {status:"packing",records,pending,tiles:result.tiles};
    }
    if (result.status !== "feasible_relaxation" || !forced.split) {
      records.push({trail, status:result.status==="feasible_relaxation" ?
        "fractional_corner_floorplan":"unresolved_lp", derived:forced.derived,result});
      continue;
    }
    const split=forced.split;
    const p = node => {
      const group=compact.components[node];
      return group===compact.zero ? 0 : group===compact.top ? side : result.point[compact.variable[group]];
    };
    const ranked=split.options.map(choice=>({choice,violation:choice.edges.reduce((sum,[a,b,s])=>
      sum+Math.max(0,p(a)+s-p(b)),0)})).sort((a,b)=>b.violation-a.violation);
    records.push({trail,status:"split_contact",tile:split.tile,face:split.face,endpoint:split.endpoint,
      options:split.options,derived:forced.derived,deficit:result.deficit,pointArea:result.area});
    for (const {choice} of ranked) pending.push([...trail, {tile:split.tile,face:split.face,
      endpoint:split.endpoint,neighbor:choice.neighbor,edges:choice.edges}]);
  }
  const unresolved=records.some(row=>row.status==="fractional_corner_floorplan"||row.status==="unresolved_lp");
  return {status:pending.length?"search_limit":unresolved?"relaxation_survivors":"certified_exhausted",
    records,pending,elapsedMs:(previous?.elapsedMs||0)+Date.now()-started};
}
