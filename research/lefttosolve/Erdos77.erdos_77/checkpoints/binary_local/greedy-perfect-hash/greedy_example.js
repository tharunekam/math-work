function greedyPerfectFive(m) {
  if (!Number.isSafeInteger(m) || m < 5 || m > 40) throw Error('Expected 5..40 rows');
  const tuples=[];
  for(let a=0;a<m;a++) for(let b=a+1;b<m;b++) for(let c=b+1;c<m;c++)
    for(let d=c+1;d<m;d++) for(let e=d+1;e<m;e++) tuples.push([a,b,c,d,e]);
  let uncovered=tuples.slice();
  const columns=[], receipts=[];
  const scale=[120,120,150,250,625,3125];
  while(uncovered.length) {
    const color=new Int8Array(m).fill(-1);
    const inc=Array.from({length:m},()=>[]);
    uncovered.forEach((tuple,i)=>tuple.forEach(x=>inc[x].push(i)));
    const mask=new Uint8Array(uncovered.length), depth=new Uint8Array(uncovered.length);
    const live=new Uint8Array(uncovered.length).fill(1);
    let score=120*uncovered.length;
    const byRow=[];
    for(let x=0;x<m;x++) {
      const options=Array(5).fill(score);
      for(const i of inc[x]) {
        if(!live[i])continue;
        for(let z=0;z<5;z++) options[z]+=(mask[i]&(1<<z)?0:scale[depth[i]+1])-scale[depth[i]];
      }
      if(options.reduce((a,b)=>a+b,0)!==5*score)throw Error('Failed conditional mean');
      const best=Math.max(...options),z=options.indexOf(best);
      if(best<score)throw Error('Score decreased');
      color[x]=z;byRow.push({row:x, chosen:z, scores:options});score=best;
      for(const i of inc[x]) {
        if(mask[i]&(1<<z))live[i]=0;
        mask[i]|=1<<z;depth[i]++;
      }
    }
    const next=uncovered.filter(tuple=>new Set(tuple.map(x=>color[x])).size!==5);
    if(score!==(uncovered.length-next.length)*3125||next.length*625>uncovered.length*601)
      throw Error('Incorrect final count');
    columns.push(Array.from(color));receipts.push({before:uncovered.length,after:next.length,
      initial_score:120*uncovered.length,final_score:score,minimum_score_gain:Math.min(...byRow.map((x,i)=>Math.max(...x.scores)-(i?Math.max(...byRow[i-1].scores):120*uncovered.length)))});
    uncovered=next;
  }
  for(const tuple of tuples) {
    if(!columns.some(column=>new Set(tuple.map(x=>column[x])).size===5))throw Error('Uncovered tuple');
  }
  return {rows:m,tuple_count:tuples.length,column_count:columns.length,columns,receipts};
}

console.log(JSON.stringify([5, 8, 12, 17, 25].map(greedyPerfectFive)));
