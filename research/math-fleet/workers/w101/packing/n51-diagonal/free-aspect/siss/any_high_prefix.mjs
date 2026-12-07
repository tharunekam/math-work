// Search all prefix lengths in an interval at once. The next mandatory label
// is missing below either the requested minimum N or the largest label already
// used. Every completion must contain that label, even if it extends farther.
export function anyPrefixPartition(boards,anchor,minN,maxN,cap=5000000) {
  if(minN<1||maxN<minN||maxN>126)throw Error("Unsupported prefix range");
  const full=(1n<<BigInt(maxN))-1n, masks=boards.filter(m=>m>0n&&!(m&~full)&&!(m&anchor));
  const rows=Array.from({length:maxN},()=>[]),parts=masks.map(m=>[0,32,64,96].map(i=>Number(m>>BigInt(i)&4294967295n)));
  for(let i=0;i<masks.length;i++)for(let w=0;w<4;w++)for(let v=parts[i][w];v;v=(v^(v&-v))>>>0)
    rows[32*w+31-Math.clz32(v&-v)].push(i);
  const rank=Array.from({length:maxN},(_,i)=>i).sort((i,j)=>rows[i].length-rows[j].length);
  const prefixes=Array.from({length:maxN+1},(_,i)=>(1n<<BigInt(i))-1n),dead=new Set,trail=[];
  let nodes=0,comparisons=0,limited=false,matched=null;
  function dfs(used) {
    nodes++;if(comparisons>cap){limited=true;return false;}
    const needed=Math.max(minN,used.toString(2).length),missing=prefixes[needed]&~used;
    if(!missing && trail.length) {matched=needed;return true;}
    if(dead.has(used))return false;
    const d=[0,32,64,96].map(i=>Number(used>>BigInt(i)&4294967295n));
    let best=null;
    for(const j of rank) {
      if(!(missing&1n<<BigInt(j)))continue;
      const eligible=[];
      for(const i of rows[j]) {
        comparisons++;const p=parts[i];
        if((p[0]&d[0])||(p[1]&d[1])||(p[2]&d[2])||(p[3]&d[3]))continue;
        eligible.push(i);if(best&&eligible.length>=best.length)break;
      }
      if(!eligible.length){dead.add(used);return false;}
      if(!best||eligible.length<best.length)best=eligible;
      if(best.length===1)break;
    }
    // If the specified first board is itself an entire prefix, another board
    // has to cover the following label for a nontrivial partition.
    if(!best) {if(needed===maxN)return false;best=rows[needed].filter(i=>!(masks[i]&used));}
    for(const i of best){trail.push(i);if(dfs(used|masks[i]))return true;trail.pop();if(limited)return false;}
    dead.add(used);return false;
  }
  const ok=dfs(anchor),chosen=ok?trail.map(i=>masks[i]):[];
  if(ok&&chosen.reduce((m,b)=>{if(m&b)throw Error("overlap");return m|b;},anchor)!==prefixes[matched])throw Error("incomplete prefix");
  return {status:ok?"witness":limited?"partial":"excluded",n:matched,chosen:chosen.map(m=>m.toString(16)),nodes,comparisons};
}
