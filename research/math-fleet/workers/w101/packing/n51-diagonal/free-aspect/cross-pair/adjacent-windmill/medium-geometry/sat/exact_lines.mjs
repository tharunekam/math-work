/** Propagate on selected horizontal or vertical lines of an exact tiling.
 * A rectangle meeting a line contributes its complete orthogonal extent.
 * A three-way decision diagram keeps "miss", "narrow" and "wide" tied to
 * the same orientation and the same two integer-coordinate order variables.
 */
export function addExactLines({S,shapes,variable,clause,one}, lines) {
  const stats={lines:0,states:0,impossible:0};
  function both(a,b){
    if(a===-one||b===-one||a===-b)return -one;
    if(a===one||a===b)return b;if(b===one)return a;
    const q=variable();clause(-q,a);clause(-q,b);clause(q,-a,-b);return q;
  }
  const seen=new Set;
  for(const [axis,t] of lines){
    if((axis!==0&&axis!==1)||!Number.isInteger(t)||t<0||t>=S)throw Error('invalid line');
    const key=axis+':'+t;if(seen.has(key))continue;seen.add(key);stats.lines++;
    const tiles=shapes.map(p=>{
      const z=axis===0?p.x:p.y,hit=both(-z.start(t+1),z.end(t+1));
      return {hit,wide:p.wide,shortMode:axis===0?p.long:p.short,longMode:axis===0?p.short:p.long};
    }).filter(p=>p.hit!==-one).sort((a,b)=>Math.max(b.shortMode,b.longMode)-Math.max(a.shortMode,a.longMode));
    const n=tiles.length,allowed=Array(n+1);allowed[n]=1n;
    for(let i=n-1;i>=0;i--){
      const p=tiles[i],after=allowed[i+1];
      allowed[i]=(p.hit===one?0n:after)|
        (p.wide===one?0n:after<<BigInt(p.shortMode))|
        (p.wide===-one?0n:after<<BigInt(p.longMode));
    }
    const memo=Array.from({length:n},()=>new Map);
    function state(i,sum){
      if(sum<0||!((allowed[i]>>BigInt(sum))&1n)){stats.impossible++;return -one;}
      if(i===n)return one;
      if(memo[i].has(sum))return memo[i].get(sum);
      const p=tiles[i],q=variable();memo[i].set(sum,q);stats.states++;
      if(p.hit!==one)clause(-q,p.hit,state(i+1,sum));
      if(p.wide!==one)clause(-q,-p.hit,p.wide,state(i+1,sum-p.shortMode));
      if(p.wide!==-one)clause(-q,-p.hit,-p.wide,state(i+1,sum-p.longMode));
      return q;
    }
    clause(state(0,S));
  }
  return stats;
}
