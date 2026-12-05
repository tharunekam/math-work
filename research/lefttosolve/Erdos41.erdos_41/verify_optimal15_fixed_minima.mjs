// Independent scalar exhaustion for the optimal 15-point fixed prefix.
const origin=[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074];
const cases=[
  [1909,2048,[3818]], [1909,2048,[3818,4565]],
  [303,289,[3818,5151,6074]], [6379,5832,[4068,4815,6379,7339]],
  [8967,8000,[3869,4778,6308,7517,8967]],
];
function cache(row) {
  const triples=new Set(), pairs=[];
  for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) {
    const v=row[i]+row[j]; pairs.push(v);
    for(let k=j;k<row.length;k++) {
      const sum=v+row[k];
      if(triples.has(sum)) throw Error('non-B3 witness or enumerated row');
      triples.add(sum);
    }
  }
  return {triples,pairs};
}
function check([p,q,extension]) {
  const witness=[...origin,...extension];cache(witness);
  const costs=witness.map((v,i)=>q*v-p*(i+1)**3);
  if(Math.max(...costs)!==0)throw Error('incorrect attaining price');
  let rows=[origin]; const levels=[1], twiceOnly=new Set();
  for(let rank=16;rank<=witness.length;rank++) {
    const cap=Math.floor((p*rank**3-1)/q), next=[];
    for(const row of rows) {
      const {pairs,triples}=cache(row);
      for(let x=row.at(-1)+1;x<=cap;x++) {
        if(pairs.some(sum=>triples.has(x+sum)))continue;
        if(row.some(a=>triples.has(2*x+a))) {twiceOnly.add(x);continue;}
        next.push([...row,x]);
      }
    }
    rows=next;levels.push(rows.length);
  }
  if(rows.length)throw Error('strictly improving extension found');
  return {depth:witness.length,price:p+'/'+q,extension,tightRank:costs.indexOf(0)+1,
    strictLevels:levels,onlyTwoCopy:Array.from(twiceOnly).sort((a,b)=>a-b)};
}
console.log(JSON.stringify({command:'node verify_optimal15_fixed_minima.mjs',origin,cases:cases.map(check)},null,2));
