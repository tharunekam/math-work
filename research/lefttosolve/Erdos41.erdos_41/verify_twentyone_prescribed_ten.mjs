// Strict rational-price replay for one prescribed ten-rank family.
// Run with Node.js 20 or later. Each set bit denotes one ordinary integer sum.
const originalRoot=[0,6,14,23,47,68,120,252,324,540], witness=[0,6,14,23,47,68,120,252,324,540,725,1513,1930,2779,3532,4370,5284,6097,7145,8294,9358];
const root=[...originalRoot];
if(process.argv[2]!==undefined) root[9]=Number(process.argv[2]);
const p=5284, q=4913, depth=21;
const ceilings=Array.from({length:depth+1},(_,i)=>Math.floor((p*i**3-1)/q));
const upperMasks=ceilings.map(x=>x<0?0n:(1n<<BigInt(x+1))-1n);
const lowIndex=bit=>{const s=bit.toString(16);return 4*(s.length-1)+({1:0,2:1,4:2,8:3}[s[0]]);};
function masks(row){
  let single=0n,pair=0n,triple=0n;
  for(const x of row){const s=BigInt(x);single|=1n<<s;pair|=single<<s;triple|=pair<<s;}
  return [single,pair,triple];
}
function exclusions(row,triple){
  let twice=0n,once=0n;
  for(const x of row)twice|=triple>>BigInt(x);
  for(const x of row)once|=twice>>BigInt(x);
  return [twice,once];
}
function children(row,rank){
  const [, ,triple]=masks(row),[twice,once]=exclusions(row,triple);
  let choices=upperMasks[rank]&~(once|((1n<<BigInt(row.at(-1)+1))-1n));
  const out=[];
  while(choices){const bit=choices&-choices;choices-=bit;const x=lowIndex(bit);if(!(twice>>BigInt(2*x)&1n))out.push(x);}
  return out;
}
function exhaust(row){
  let visits=0;
  function visit(single,pair,triple){
    visits++;
    if(row.length===depth)throw Error("strictly better B3 row "+row);
    const k=row.length,last=row.at(-1);
    if(last>=ceilings[k+1])return;
    const [twice,once]=exclusions(row,triple);
    const before=(1n<<BigInt(last+1))-1n;
    let choices=upperMasks[k+1]&~(once|before);
    if(!choices)return;
    // All eventual descendants must still be legal against this whole prefix.
    if(k>=15&&depth-k>=3){
      let future=upperMasks[depth]&~(once|before),available=0;
      while(future&&available<depth-k){
        const bit=future&-future;future-=bit;
        if(!(twice>>BigInt(2*lowIndex(bit))&1n))available++;
      }
      if(available<depth-k)return;
    }
    while(choices){
      const bit=choices&-choices;choices-=bit;const x=lowIndex(bit),s=BigInt(x);
      if(twice>>(2n*s)&1n)continue;
      row.push(x);
      const nextSingle=single|bit,nextPair=pair|(nextSingle<<s);
      visit(nextSingle,nextPair,triple|(nextPair<<s));row.pop();
    }
  }
  visit(...masks(row));return visits;
}
const triples=new Set();
for(let i=0;i<witness.length;i++){
  if(i&&witness[i-1]>=witness[i]||q*witness[i]>p*(i+1)**3)throw Error("witness rank");
  for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const sum=witness[i]+witness[j]+witness[k];if(triples.has(sum))throw Error("witness collision");
    triples.add(sum);
  }
}
if(triples.size!==1771||witness[16]*q!==p*17**3||
   !originalRoot.every((x,i)=>witness[i]===x))throw Error("wrong witness");
if(!Number.isSafeInteger(root[9])||!children(root.slice(0,9),10).includes(root[9]))throw Error("invalid prescribed tenth entry");
const fibers=[];
for(const x of children(root,11)){
  const r=[...root,x],ys=children(r,12);
  let nodes=0;
  for(const y of ys)nodes+=exhaust([...r,y]);
  fibers.push({rank11:x,rank12_subtrees:ys.length,nodes});
}
const result={root,price:[p,q],witness,strict_rank11_fibers:fibers.length,
  strict_rank12_subtrees:fibers.reduce((n,z)=>n+z.rank12_subtrees,0),
  visited_below_rank12:fibers.reduce((n,z)=>n+z.nodes,0),cheaper_completions:0,fibers};
if(root[9]===originalRoot[9]&&(result.strict_rank11_fibers!==233||result.strict_rank12_subtrees!==9755||
   result.visited_below_rank12!==20629544))throw Error("replay count changed");
console.log(JSON.stringify(result,null,2));
