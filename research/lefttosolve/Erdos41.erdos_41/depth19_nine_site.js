'use strict';
// node depth19_nine_site.js [tenthValue]
// Each printed record closes one entire tenth-site subtree under the indicated
// strict minimax bound. With no argument all admissible tenth sites are visited.
const prefix = [0,3,18,26,43,107,161,263,496];
const initial = [2003,2048];
function state(row) {
  let values=0n, pairs=0n, triples=0n;
  const pairSums=[];
  for (let i=0;i<row.length;i++) {
    values |= 1n << BigInt(row[i]);
    for (let j=i;j<row.length;j++) {
      const sum=row[i]+row[j];
      pairs |= 1n << BigInt(sum);
      pairSums.push(sum);
      for (let k=j;k<row.length;k++) triples |= 1n << BigInt(sum+row[k]);
    }
  }
  return {values,pairs,triples,pairSums};
}
function extend(old,x,row) {
  const shift=BigInt(x);
  return {
    values:old.values | (1n<<shift),
    pairs:old.pairs | (old.values<<shift) | (1n<<(2n*shift)),
    triples:old.triples | (old.pairs<<shift) | (old.values<<(2n*shift)) | (1n<<(3n*shift)),
    pairSums:[...old.pairSums,...row.map(y=>x+y)]
  };
}
function admissible(row,old,rank,price,visit) {
  const max=Math.floor((price[0]*rank**3-1)/price[1]);
  let single=0n;
  for (const p of old.pairSums) single |= old.triples>>BigInt(p);
  let attempts=0;
  for (let x=row.at(-1)+1;x<=max;x++) {
    attempts++;
    const bit=BigInt(x);
    if ((single>>bit)&1n || (old.triples>>(2n*bit))&old.values) continue;
    visit(x);
  }
  return attempts;
}
function subtree(seed,cutoff=initial) {
  const row=seed.slice();
  let price=cutoff.slice(), best=null, nodes=0, attempts=0;
  const levels=Array(20).fill(0);
  function dfs(old) {
    nodes++;
    levels[row.length]++;
    const next=row.length+1;
    const localAttempts=admissible(row,old,next,price,x=>{
      row.push(x);
      if (next===19) {
        levels[19]++;
        let p=0,q=1;
        row.forEach((a,i)=>{if (a*q>p*(i+1)**3) {p=a;q=(i+1)**3;}});
        if (p*price[1]<price[0]*q) {price=[p,q];best=row.slice();}
      } else {
        dfs(extend(old,x,row));
      }
      row.pop();
    });
    attempts+=localAttempts;
  }
  dfs(state(row));
  return {seed,cutoff,price,best,nodes,attempts,levels};
}
function tenthSites() {
  const out=[];
  admissible(prefix,state(prefix),10,initial,x=>out.push(x));
  return out;
}
if (typeof module!=='undefined' && require.main===module) {
  let candidates=tenthSites();
  if (process.argv.length===3) {
    const selected=Number(process.argv[2]);
    if (!candidates.includes(selected)) throw Error('inadmissible tenth site');
    candidates=[selected];
  }
  for (const x of candidates)
    console.log(JSON.stringify(subtree([...prefix,x])));
}
