export function skylinePartitionCodec(){
 function compressSkyline(skyline){
  const runs=[];
  for(const height of skyline){
   const last=runs.at(-1);
   if(last&&last[1]===height)last[0]++;
   else runs.push([1,height]);
  }
  return runs;
 }
 function expandSkyline(runs,side){
  const result=[];
  for(const [length,height] of runs){
   if(!Number.isSafeInteger(length)||length<1||!Number.isSafeInteger(height)||height<0||height>side)throw Error("Invalid skyline run");
   for(let i=0;i<length;i++)result.push(height);
  }
  if(result.length!==side)throw Error("Wrong skyline width");
  return result;
 }
 function encode(state){
  const {rootPartition,metrics,nodes,status}=state;
  if(!rootPartition)throw Error("Expected a root partition");
  const frames=state.frames.map((frame,depth)=>{
   if(depth===0)return {cursor:frame.cursor,choiceCount:frame.choices.length};
   const encoded={runs:compressSkyline(frame.skyline),remaining:frame.remaining,entered:frame.entered,placed:frame.placed};
   if(frame.choices!==undefined)encoded.choices=frame.choices.map(choice=>[choice.index,choice.tile,choice.cost]);
   if(frame.cursor!==undefined)encoded.cursor=frame.cursor;
   return encoded;
  });
  const result={rootPartition,metrics,nodes,status,frames};
  if(state.tiles)result.tiles=state.tiles;
  return result;
 }
 function decode(encoded,frozen){
  const originalRoot=frozen.frames[0];
  const partition=encoded.rootPartition;
  if(!originalRoot||partition.originalNodeCount!==frozen.nodes||partition.originalRootChoiceCount!==originalRoot.choices.length)throw Error("Checkpoint identifies a different frozen root");
  const frames=encoded.frames.map((frame,depth)=>{
   if(depth===0){
    if(frame.choiceCount!==partition.rootChoiceIndex+1||frame.cursor<0||frame.cursor>frame.choiceCount)throw Error("Invalid root interval");
    return {...originalRoot,skyline:originalRoot.skyline.slice(),choices:originalRoot.choices.slice(0,frame.choiceCount),cursor:frame.cursor};
   }
   const result={skyline:expandSkyline(frame.runs,frozen.side),remaining:frame.remaining,entered:frame.entered,placed:frame.placed};
   if(frame.choices!==undefined)result.choices=frame.choices.map(([index,tile,cost])=>({index,tile,cost}));
   if(frame.cursor!==undefined)result.cursor=frame.cursor;
   return result;
  });
  const state={...frozen,nodes:encoded.nodes,metrics:{...encoded.metrics},frames,status:encoded.status,rootPartition:{...partition}};
  if(encoded.tiles)state.tiles=encoded.tiles;
  return state;
 }
 return {encode,decode};
}
