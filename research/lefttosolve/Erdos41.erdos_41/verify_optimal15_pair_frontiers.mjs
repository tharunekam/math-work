// Fixed-price replay from pair sums and old differences of the prescribed row.
const origin = [0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074];
const cases = [
  [477,400,[4068,4977,6925,7672,9540,10873]],
  [13163,10648,[4368,5277,6926,7673,9563,11013,13163]],
  [8898,6859,[3969,5302,6380,8898,10214,11735,13384,15155]],
  [2363,1728,[4331,5664,7637,8546,10738,12107,13970,16316,18904]],
  [3763,2662,[4883,5843,8232,8979,10543,12491,15052,17025,19398,22052]],
  [22848,15625,[4022,6082,8075,8984,10957,12166,15178,17432,20171,22848,25549]],
];
function check([numerator, denominator, tail]) {
  const row = [...origin,...tail], sums = new Set();
  for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) for(let k=j;k<row.length;k++) {
    const sum=row[i]+row[j]+row[k];
    if(sums.has(sum)) throw Error('triple-sum collision in the proposed witness');
    sums.add(sum);
  }
  const slacks=row.map((x,i)=>numerator*(i+1)**3-denominator*x);
  if(Math.min(...slacks)!==0) throw Error('wrong witness price');
  const levels=Array(tail.length+1).fill(0);
  function visit(prefix) {
    const size=prefix.length;levels[size-origin.length]++;
    if(size===row.length) throw Error('strict improvement found');
    const cap=Math.floor((numerator*(size+1)**3-1)/denominator);
    const last=prefix.at(-1);
    if(cap<=last)return;
    const pairs=[], differences=new Set();
    let pairMask=0n;
    for(let i=0;i<size;i++)for(let j=i;j<size;j++) {
      const s=prefix[i]+prefix[j];pairs.push(s);
      pairMask|=1n<<BigInt(s);
      differences.add(prefix[j]-prefix[i]);
    }
    let pairDifferences=0n;
    for(const s of pairs)pairDifferences|=pairMask>>BigInt(s);
    let forbidden=0n;
    for(const a of prefix)forbidden|=pairDifferences<<BigInt(a);
    // Scan fixed 32-bit slices: signed JavaScript bitwise results are converted to unsigned.
    for(let lo=last+1;lo<=cap;lo+=32) {
      const width=Math.min(32,cap-lo+1);
      const mask=(1n<<BigInt(width))-1n;
      let candidates=Number((~(forbidden>>BigInt(lo)))&mask);
      while(candidates) {
        const bit=candidates&-candidates;
        const x=lo+31-Math.clz32(bit);
        candidates=(candidates&(candidates-1))>>>0;
        if(2*x<=3*last && pairs.some(s=>differences.has(2*x-s)))continue;
        visit([...prefix,x]);
      }
    }
  }
  visit(origin);
  return {depth:row.length, price:numerator+'/'+denominator, tail,
    tightRank:slacks.indexOf(0)+1, distinctTriples:sums.size, strictLevels:levels};
}
const depth = process.argv[2] === undefined ? null : Number(process.argv[2]);
const selected = depth === null ? cases : cases.filter(c => origin.length+c[2].length===depth);
if (selected.length===0) throw Error('unknown fixed-prefix depth');
const command = 'node verify_optimal15_pair_frontiers.mjs'+(depth===null?'':' '+depth);
console.log(JSON.stringify({command,origin,cases:selected.map(check)},null,2));
