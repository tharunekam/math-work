export function coalesceSinglePair(boards,sides,scale,checkBoard) {
  const original=boards.map((rows,i)=>checkBoard(rows,sides[i],sides[i]));
  if(original.some(v=>v.unused)||sides.some(v=>v%2))throw Error("full even squares required");
  const byScale=new Map();
  for(let g=0;g<boards.length;g++)for(const tile of boards[g]){
    const j=Math.ceil(tile[0]/2);
    if(!byScale.has(j))byScale.set(j,[]);
    byScale.get(j).push({g,tile});
  }
  function join(records){
    if(records.length!==2||records[0].g!==records[1].g)return null;
    let a=records[0].tile,b=records[1].tile;
    if(a[2]===b[2]&&a[4]===b[4]&&(a[1]+a[3]===b[1]||b[1]+b[3]===a[1]))
      return [Math.min(a[1],b[1]),a[2],a[3]+b[3],a[4]];
    if(a[1]===b[1]&&a[3]===b[3]&&(a[2]+a[4]===b[2]||b[2]+b[4]===a[2]))
      return [a[1],Math.min(a[2],b[2]),a[3],a[4]+b[4]];
    return null;
  }
  for(const [j,pair] of byScale){
    if(pair.length!==2||pair.map(v=>v.tile[0]).sort((a,b)=>a-b).join(",")!==[2*j-1,2*j].join(","))throw Error("wrong pair");
    if(j!==scale&&!join(pair))throw Error("another pair is broken");
  }
  const pair=byScale.get(scale);
  if(pair[0].g!==pair[1].g)throw Error("single unpaired member cannot occupy an even square");
  const group=pair[0].g, transpose=pair[0].tile[3]%2===0;
  function swap(row){const [k,x,y,w,h]=row;return [k,y,x,h,w];}
  const aligned=boards[group].map(row=>transpose?swap(row):row.slice());
  const [left,right]=aligned.filter(t=>Math.ceil(t[0]/2)===scale).sort((a,b)=>a[1]-b[1]);
  if(left[2]!==right[2]||left[4]!==2*scale||right[4]!==2*scale||right[3]%2!==1)throw Error("odd-side intervals do not coincide");
  const start=left[1]+left[3], end=right[1], y=left[2], height=2*scale;
  if(end<start)throw Error("overlap");
  const moved=new Set(), member=aligned.filter(t=>t[1]>=start&&t[1]+t[3]<=end&&t[2]>=y&&t[2]+t[4]<=y+height);
  if(member.reduce((a,t)=>a+t[3]*t[4],0)!==(end-start)*height)throw Error("middle rectangle incomplete");
  for(const t of member)moved.add(t[0]);
  for(const t of member)if(!moved.has(t[0]%2?t[0]+1:t[0]-1))throw Error("middle block split a paired domino");
  const newBoard=aligned.map(row=>{const r=row.slice();if(r[0]===right[0])r[1]=start;else if(moved.has(r[0]))r[1]+=right[3];return transpose?swap(r):r;});
  const out=boards.map((b,i)=>i===group?newBoard:b);
  if(checkBoard(newBoard,sides[group],sides[group]).unused!==0)throw Error("translated tiles lost area");
  for(const j of byScale.keys()){
    const pair=[];for(let g=0;g<out.length;g++)for(const t of out[g])if(Math.ceil(t[0]/2)===j)pair.push({g,tile:t});
    if(!join(pair))throw Error("failed to coalesce all pairs");
  }
  return {boards:out,moved:[...moved],distance:end-start};
}
