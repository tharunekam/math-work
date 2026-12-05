function add(state,x) {
  const k=BigInt(x),{each,pairs,triples}=state;
  return {each:each|(1n<<k),pairs:pairs|(each<<k)|(1n<<(2n*k)),
    triples:triples|(pairs<<k)|(each<<(2n*k))|(1n<<(3n*k))};
}
function shifts(mask,row) {
  let out=0n;for(const a of row)out|=mask>>BigInt(a);return out;
}
function lowerCost(x,y) { return x[0]*y[1]<y[0]*x[1]; }
function cost(row) {
  let best=[0,1];for(let i=0;i<row.length;i++){const v=[row[i],(i+1)**3];if(lowerCost(best,v))best=v;}return best;
}
function stateOf(row) {return row.reduce(add,{each:0n,pairs:0n,triples:0n});}
function greedy(row) {
  const once=shifts(stateOf(row).triples,row),blocked=shifts(once,row);
  for(let x=row.at(-1)+1;x<=3*row.at(-1)+1;x++)
    if(((blocked>>BigInt(x))&1n)===0n && ((once>>BigInt(2*x))&1n)===0n)return [...row,x];
  throw Error('upper extension missing');
}
function exact(seed) {
  let best=seed, bound=cost(seed),visits=0;
  const rmax=seed.length;
  function visit(row,state,score) {
    visits++;
    if(row.length===rmax){best=[...row];bound=score;return;}
    const cube=(row.length+1)**3,cap=Math.floor((bound[0]*cube-1)/bound[1]);
    const start=row.at(-1)+1;
    if(start>cap)return;
    const once=shifts(state.triples,row),blocked=shifts(once,row);
    for(let lo=start;lo<=cap;lo+=32) {
      if(!lowerCost([lo,cube],bound))return;
      const width=Math.min(32,cap-lo+1);
      let candidates=Number((~(blocked>>BigInt(lo)))&((1n<<BigInt(width))-1n));
      while(candidates) {
        const bit=candidates&-candidates;
        const x=lo+31-Math.clz32(bit);candidates=(candidates&(candidates-1))>>>0;
        const term=[x,cube],next=lowerCost(score,term)?term:score;
        if(lowerCost(next,bound) && ((once>>BigInt(2*x))&1n)===0n) {
            row.push(x);visit(row,add(state,x),next);row.pop();
        }
      }
    }
  }
  visit([...root],stateOf(root),cost(root));
  function gcd(a,b){return b?gcd(b,a%b):a;}const d=gcd(...bound);
  return {depth:rmax,price:[bound[0]/d,bound[1]/d],tail:best.slice(root.length),visits};
}

const [seedText, incumbentText] = process.argv.slice(2);
if (!seedText || !incumbentText) throw Error('usage: node optimize_depth16_five_seed.mjs fiveSeedJSON incumbentRowJSON');
const root=JSON.parse(seedText), incumbent=JSON.parse(incumbentText);
if(root.length!==5 || incumbent.length!==16)throw Error('invalid row length');
function valid(row) {
  if(row.some((x,i)=>!Number.isSafeInteger(x)||x<0||(i>0&&x<=row[i-1])))return false;
  const sums=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const t=row[i]+row[j]+row[k];if(sums.has(t))return false;sums.add(t);
  }
  return true;
}
if(!valid(root)||!valid(incumbent))throw Error('invalid B3 row');
const result=exact(incumbent);
const row=lowerCost(result.price,cost(incumbent))?[...root,...result.tail]:incumbent;
if(!valid(row))throw Error('invalid search output');
console.log(JSON.stringify({prefix:root,price:result.price,row,visits:result.visits}));
