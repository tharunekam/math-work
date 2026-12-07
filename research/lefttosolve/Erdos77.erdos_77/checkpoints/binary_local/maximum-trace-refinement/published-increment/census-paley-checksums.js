function checkChecksum() {
  const R=new Set([1,2,4,8,9,13,15,16]);
  const core=[0,1,3,7,8], rep=[9,6,10,12,4];
  const pairs=[[0,1],[0,3],[1,3],[0,7],[1,7],[3,7],[0,8],[1,8],[3,8],[7,8]];
  const edge=(a,b)=>R.has((a+17-b)%17);
  const rows=pairs.map(([a,b])=>rep.flatMap((u,i)=>
    edge(u,a)===edge(a,b)&&edge(u,b)===edge(a,b)?[i]:[]));
  const checks=[];
  for(let p=0;p<10;p++)for(let q=0;q<10;q++){
    const hits=Array(5).fill(0);
    for(const x of rows[p]) for(const y of rows[q]) hits[(y+10-2*x)%5]++;
    if(Math.max(...hits)>1||!hits.includes(0))throw Error("invalid rectangle");
    checks.push({p,q,checksums:hits});
  }
  let inj=0,all=0;
  for(let k=0;k<5**5;k++) {
    let five=Array.from({length:5},(_,i)=>Math.floor(k/(5**i))%5);
    inj+=new Set(five).size===5?1:0; all++;
  }
  if(inj!==120||all-inj!==3005)throw Error("invalid hash count");
  return {core,representatives:rep,old_edges:pairs,restricted_rows:rows,rectangles:checks,
    five_letter_functions:all,onto_functions:inj,nononto_functions:all-inj,
    integer_margin:String(625n*200n**5n-601n*201n**5n)};
}
if(typeof process!=="undefined" && process.argv[1])
  process.stdout.write(JSON.stringify(checkChecksum(),null,2)+"\n");
