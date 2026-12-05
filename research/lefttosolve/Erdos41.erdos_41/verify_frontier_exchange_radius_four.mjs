import { readFileSync } from "node:fs";

function seededSearch(seed, target, num, den, budget, allResults = false) {
  const cap = Array.from({length:target+1},(_,i)=>Math.floor(num*i**3/den));
  const counts=Array(target+1).fill(0), survivors=[];
  let stopped=false, visited=0, complete=0;
  function find(row, single, pair, triple) {
    if (stopped) return;
    if (++visited>budget) {stopped=true;return;}
    const depth=row.length;
    counts[depth]++;
    if(depth===target) {
      complete++;
      if(survivors.length<4000) survivors.push([...row]);
      if(!allResults) stopped=true;
      return;
    }
    const top=cap[depth+1];
    let two=0n,one=0n;
    for(const x of row) two |= triple >> BigInt(x);
    for(const x of row) one |= two >> BigInt(x);
    const high=(1n<<BigInt(top+1))-1n,low=(1n<<BigInt(row[depth-1]+1))-1n;
    let options=high & ~(one|low);
    while(options>0n && !stopped) {
      const bit=options&-options,x=bit.toString(2).length-1,s=BigInt(x);
      options-=bit;
      if((two & (1n<<(2n*s)))!==0n)continue;
      const nextSingle=single|bit,nextPair=pair|(nextSingle<<s),nextTriple=triple|(nextPair<<s);
      row.push(x);find(row,nextSingle,nextPair,nextTriple);row.pop();
    }
  }
  let single=0n,pair=0n,triple=0n;
  for (const x of seed){const shift=BigInt(x);single|=1n<<shift;pair|=single<<shift;triple|=pair<<shift;}
  find([...seed],single,pair,triple);
  return {target,price:[num,den],visited,depth_counts:counts.slice(seed.length),complete,
    survivors,budget_exhausted:visited>budget,fully_explored:visited<=budget && (complete===0||allResults)};
}

function swapExtend(baseRow, removed, target=20, coefficient=[1,1], budget=1200000, maxHits=1) {
  const anchors=baseRow.filter((_,i)=>!removed.includes(i));
  const cap=Array.from({length:target+1},(_,i)=>Math.floor(coefficient[0]*i**3/coefficient[1]));
  const blockedOld=0n;
  const high=(1n<<BigInt(cap[target]+1))-1n;
  let visit=0, cut=0, done=false;
  const witnesses=[];
  function enough(sorted,left) {
    for(let k=0;k<sorted.length;k++)if(sorted[k]>cap[k+left+1])return false;
    return true;
  }
  function walk(sorted,single,pair,triple,minimum) {
    if(done)return;
    if(++visit>budget){done=true;return;}
    const left=target-sorted.length;
    if(!enough(sorted,left)){cut++;return;}
    if(left===0){witnesses.push([...sorted]);if(witnesses.length>=maxHits)done=true;return;}
    let twice=0n,once=0n;
    for(const a of sorted)twice|=triple>>BigInt(a);
    for(const a of sorted)once|=twice>>BigInt(a);
    let possible=high&~(once|single|blockedOld|((1n<<BigInt(minimum))-1n));
    const options=[];
    while(possible) {
      const bit=possible&-possible,x=bit.toString(2).length-1,s=BigInt(x);
      possible-=bit;
      if(((twice>>(2n*s))&1n) || ((triple>>(3n*s))&1n))continue;
      options.push(x);
    }
    if(options.length<left){cut++;return;}
    let oldCount=0,newCount=0;
    for(let k=1;k<=target;k++){
      while(oldCount<sorted.length&&sorted[oldCount]<=cap[k])oldCount++;
      while(newCount<options.length&&options[newCount]<=cap[k])newCount++;
      if(oldCount+Math.min(left,newCount)<k){cut++;return;}
    }
    for(let t=0;t<=options.length-left&&!done;t++) {
      const x=options[t],s=BigInt(x),bit=1n<<s;
      const newer=[...sorted,x].sort((a,b)=>a-b);
      const singles=single|bit,pairs=pair|(singles<<s),triples=triple|(pairs<<s);
      walk(newer,singles,pairs,triples,x+1);
    }
  }
  let single=0n,pair=0n,triple=0n;
  for(const x of anchors){const s=BigInt(x),bit=1n<<s;single|=bit;pair|=single<<s;triple|=pair<<s;}
  walk(anchors,single,pair,triple,0);
  return {visit,cut,exhausted:visit>budget,witnesses};
}

function nearSwap(rows,r,budgetEach=300000,which=-1){const f=swapExtend;let sets=0,visits=0,limited=0,win=null,kept=0;const doneAnchors=new Set();for(let k=0;k<rows.length&&!win;k++){if(which>=0&&k%5!==which)continue;const row=rows[k],must=row.flatMap((x,i)=>x>8000?[i]:[]);if(must.length>r)continue;function walk(ix,drop){if(win)return;if(drop.length===r){if(!must.every(i=>drop.includes(i)))return;const anchors=row.filter((_,i)=>!drop.includes(i));const id=anchors.join(',');if(doneAnchors.has(id))return;doneAnchors.add(id);sets++;const z=f(row,drop,20,[1,1],budgetEach,1);visits+=z.visit;limited+=Number(z.exhausted);if(z.witnesses.length){win={k,drop,original:row,row:z.witnesses[0]};}return;}for(let i=ix;i<=row.length-(r-drop.length);i++)walk(i+1,[...drop,i]);}kept++;walk(0,[]);}return {r,kept,sets,visits,limited,win};}

const input = JSON.parse(readFileSync(new URL("./rank12-low-price-spectrum.json", import.meta.url), "utf8"));
const rows = input.price_levels.flatMap(v => {
  const r = seededSearch(v.row, 20, 11, 10, 2500000, true);
  if (!r.fully_explored || r.complete !== r.survivors.length) throw Error("incomplete family");
  return r.survivors;
});
const cost = r => Math.max(...r.map((x,i) => x/(i+1)**3));
rows.sort((a,b) => cost(a)-cost(b));
if (rows.length !== 936) throw Error("expected 936 base rows");
const all = [];
for (const r of [1,2,3]) all.push(nearSwap(rows,r));
for (let j=0;j<12;j++) all.push(nearSwap(rows.slice(78*j,78*(j+1)),4));
for (const v of all) if (v.win || v.limited) throw Error("unexpected completion or resource bound");
console.log(JSON.stringify(all, null, 2));
