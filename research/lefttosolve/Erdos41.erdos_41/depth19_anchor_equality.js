'use strict';
// node depth19_anchor_equality.js [admissibleTenth]
// Enumerate equality at 5543/18^3. Its reduced denominator forces a18=5543.
const oldNine=[0,3,18,26,43,107,161,263,496], anchor=5543;
function masks(sites) {
  let b=0n,p=0n,t=0n; const pairs=[];
  for(let i=0;i<sites.length;i++) {
    b |= 1n<<BigInt(sites[i]);
    for(let j=i;j<sites.length;j++) {
      const u=sites[i]+sites[j];p|=1n<<BigInt(u);pairs.push(u);
      for(let k=j;k<sites.length;k++) t|=1n<<BigInt(u+sites[k]);
    }
  }
  return {b,p,t,pairs,sites:sites.slice()};
}
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function anchorEquality(tenth=null) {
  if(gcd(5543,5832)!==1)throw Error('denominator');
  const possibleRanks=Array.from({length:19},(_,i)=>i+1).filter(i=>i**3%5832===0);
  if(possibleRanks.join(',')!=='18')throw Error('anchor');
  // Repetition-allowed ternary sums of the anchored seed are checked directly.
  const seed=[...oldNine,anchor], seen=new Set();
  for(let i=0;i<seed.length;i++)for(let j=i;j<seed.length;j++)for(let k=j;k<seed.length;k++) {
    const z=seed[i]+seed[j]+seed[k];
    if(seen.has(z))throw Error('illegal anchored seed');
    seen.add(z);
  }
  const byTenth={}, rows=[];
  let nodes=0,checks=0;
  function rec(regular,m) {
    nodes++;
    const rank=regular.length===17?19:regular.length+1;
    const max=Math.floor(5543*rank**3/5832), min=rank===19?anchor+1:regular.at(-1)+1;
    let banOne=0n;
    for(const p of m.pairs)banOne|=m.t>>BigInt(p);
    for(let x=min;x<=max;x++) {
      if(rank===10 && tenth!==null && x!==tenth)continue;
      checks++;
      const k=BigInt(x);
      // For an interior insertion three old-sum collision masks are necessary.
      // Cross-collisions between new groups reduce to one/two old-sum tests.
      if(((banOne>>k)&1n) || ((m.t>>(2n*k))&m.b) || ((m.t>>(3n*k))&1n)) continue;
      if(rank===10)byTenth[x]=0;
      if(rank===19) {
        rows.push([...regular,anchor,x]);byTenth[regular[9]]++;continue;
      }
      const s={b:m.b|(1n<<k),p:m.p|(m.b<<k)|(1n<<(2n*k)),
        t:m.t|(m.p<<k)|(m.b<<(2n*k))|(1n<<(3n*k)),
        pairs:[...m.pairs,...m.sites.map(y=>x+y),2*x],sites:[...m.sites,x]};
      regular.push(x);rec(regular,s);regular.pop();
    }
  }
  rec(oldNine.slice(),masks(seed));
  return {anchor,possibleRanks,nodes,checks,byTenth,rows};
}
if(typeof module!=='undefined' && require.main===module)
  console.log(JSON.stringify(anchorEquality(process.argv.length===3?Number(process.argv[2]):null),null,2));
