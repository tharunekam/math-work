export function addFreeRectangle(frame, decisions = []) {
  const existing=frame.rectangles.length;
  const newBox=Array.from({length:4},(_,i)=>frame.count+i);
  const rectangles=[...frame.rectangles.map(box=>box.slice()),newBox];
  const edges=frame.edges.slice();
  for(const node of newBox)edges.push([frame.lower,node,0],[node,frame.upper,0]);
  edges.push([newBox[0],newBox[1],1],[newBox[2],newBox[3],1]);
  const neighbors=frame.neighbors.map(faces=>faces.map(face=>face.slice()));
  neighbors.push([[],[],[],[]]);
  const separators=frame.separators.slice();
  const fixed=new Map(decisions.map(choice=>[choice.tile,choice]));
  if(fixed.size!==decisions.length)throw new Error("duplicate missing-tile order");
  const available=[];
  for(let tile=0;tile<existing;tile++){
    const choice=fixed.get(tile);
    const options=choice?[choice.face]:[0,1,2,3];
    for(const face of options){
      const axis=face<2?0:1;
      const originalBefore=Boolean(face%2);
      const before=originalBefore?tile:existing;
      const after=originalBefore?existing:tile;
      const offset=2*axis;
      neighbors[before][offset+1].push(after);
      neighbors[after][offset].push(before);
      available.push({before,after,axis});
      if(choice){
        separators.push({before,after,axis});
        edges.push([rectangles[before][offset+1],rectangles[after][offset],0]);
      }
    }
  }
  return {...frame,count:frame.count+4,rectangles,edges,neighbors,separators,
    possibleSeparators:[...frame.separators,...available],freeTile:existing};
}

export function positionFreeRectangle(frame, side, labels, engines, options = {}, previous = null) {
  const {forceCornerIncidences,compactCollapse,checkFixedPositiveLabels,linear,integerFarkas,replay}=engines;
  const pending=previous?previous.pending.slice():[[]],records=previous?previous.records.slice():[];
  const started=Date.now(),initial=records.length;
  while(pending.length&&records.length-initial<(options.nodes??200)&&Date.now()-started<(options.milliseconds??20000)){
    const decisions=pending.pop(),model=addFreeRectangle(frame,decisions);
    const forced=forceCornerIncidences(model);
    if(forced.status!=="consistent_corner_incidences"){
      records.push({decisions,status:forced.status,forced});continue;
    }
    const compact=compactCollapse({...model,edges:[...model.edges,...forced.derived]},[],side);
    if(compact.status!=="order"){records.push({decisions,status:compact.status});continue;}
    const result=checkFixedPositiveLabels(compact,labels,linear,integerFarkas,replay,true);
    if(result.status==="difference_cycle"||result.status==="farkas"){
      records.push({decisions,status:result.status,derived:forced.derived,result});continue;
    }
    if(result.status==="packing"){
      records.push({decisions,status:"packing",derived:forced.derived,result});
      return{status:"packing",tiles:result.tiles,records,pending};
    }
    if(result.status!=="free_relaxation"){
      records.push({decisions,status:"unresolved_numerical",result});continue;
    }
    const fixed=new Set(decisions.map(choice=>choice.tile));
    const box=result.boxes.at(-1);
    let chosen=null;
    for(let tile=0;tile<model.freeTile;tile++){
      if(fixed.has(tile))continue;
      const other=result.boxes[tile];
      const overlapX=Math.min(box[1],other[1])-Math.max(box[0],other[0]);
      const overlapY=Math.min(box[3],other[3])-Math.max(box[2],other[2]);
      if(overlapX<=1e-6||overlapY<=1e-6)continue;
      const area=overlapX*overlapY;
      if(!chosen||area>chosen.area)chosen={tile,area,violations:[
        box[1]-other[0],other[1]-box[0],box[3]-other[2],other[3]-box[2]]};
    }
    if(!chosen){records.push({decisions,status:"unresolved_overlap_recovery",result});continue;}
    records.push({decisions,status:"split_free_tile",tile:chosen.tile,overlapArea:chosen.area,
      violations:chosen.violations,derived:forced.derived.length});
    const branches=chosen.violations.map((violation,face)=>({violation,face})).sort((a,b)=>b.violation-a.violation);
    for(const {face} of branches)pending.push([...decisions,{tile:chosen.tile,face}]);
  }
  const unresolved=records.some(r=>r.status.startsWith("unresolved"));
  return{status:pending.length?"search_limit":unresolved?"numerical_cases":"certified_exhausted",
    pending,records,elapsedMs:(previous?.elapsedMs||0)+Date.now()-started};
}
