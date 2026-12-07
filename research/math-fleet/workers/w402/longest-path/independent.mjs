export function auditEndpoints(rows, path) {
  const n=rows.length;
  if(path.length!==n || new Set(path).size!==n || path.some(v=>v<0 || v>=n))
    throw Error('endpoint witness is not a permutation');
  for(let i=1;i<n;i++)if(!(rows[path[i-1]] & (1<<path[i])))
    throw Error('endpoint witness uses an absent edge');
}

export function checkAdmissible(rows, start, mask) {
  const n=rows.length;
  function lastStep(v,target,steps,seen) {
    if(steps===1)return Boolean(rows[v]&(1<<target));
    let possible=rows[v] & ~seen & ~(1<<target);
    while(possible) {
      const w=31-Math.clz32(possible), bit=1<<w;
      possible ^= bit;
      if(lastStep(w,target,steps-1,seen|bit))return true;
    }
    return false;
  }
  for(let y=0;y<n;y++) {
    const exclude=y===start || Boolean(rows[start] & (1<<y)) ||
      [3,7,15].some(d=>d<n && lastStep(y,start,d,1<<y));
    if(Boolean(mask&(1<<y))===exclude)throw Error('reverse cycle search disagrees');
  }
}
