const root=[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074];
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

const target=Number(process.argv[2]||24);
if(!Number.isInteger(target)||target<21||target>30)throw Error('expected target between 21 and 30');
let tail=[3869,4778,6308,7517,8967];
for(let depth=21;depth<=target;depth++) {
  const result=exact(greedy([...root,...tail]));
  console.log(JSON.stringify(result));tail=result.tail;
}
