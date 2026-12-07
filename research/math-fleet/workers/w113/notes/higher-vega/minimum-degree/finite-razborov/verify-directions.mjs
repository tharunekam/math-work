import { readFileSync } from 'node:fs';
const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
function verify(graph, data) {
  const assert = (condition, message) => { if (!condition) throw Error(message); };
  const bit = (mask, i) => (mask >> i) & 1;
  const sum = xs => xs.reduce((a,b) => a+b,0);
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const {hard,soft,patterns} = data;
  const all = Array.from({length:2048},(_,i)=>i);
  const legal = all.filter(m=>graph.edges.every(([i,j])=>!(bit(m,i) && bit(m,j))));
  const actualRows = Array(11).fill(0);
  for (const [i,j] of graph.edges) { actualRows[i] |= 1<<j; actualRows[j] |= 1<<i; }
  assert(equal(actualRows,graph.R),'actual mark rows');
  assert(legal.length===103,'mark census');
  const residual = legal.filter(m=>!actualRows.some(r=>(m&r)===m));
  assert(equal(residual,hard.concat(soft).sort((a,b)=>a-b)),'exceptional list');
  soft.forEach((s,i)=>assert(equal(legal.filter(m=>m!==s&&(m&s)===s),[hard[i]]),'soft completion'));
  const totals=[];
  const seen=new Set();
  for (const [index, c] of patterns.entries()) {
    const dir=c.directions;
    for (const sign of [1,-1]) for (let shift=0;shift<5;shift++) {
      const ds=dir.map(x=>(5+shift+sign*x)%5);
      seen.add(sum(ds.map(x=>1<<x)));
    }
    const rows=m=>actualRows.map((_,i)=>bit(m,i)).concat(dir.map(i=>+(0===(m&soft[i]))));
    const v=c.coefficients;
    assert(v.length===11+dir.length&&v.every(x=>Number.isSafeInteger(x)&&x>=0)&&dir.every((x,i)=>v[i+11]>0),'dual coefficients');
    const score=m=>sum(rows(m).map((z,i)=>z*v[i]));
    const scores=legal.map(score);
    const M=Math.max(...scores), K=sum(v);
    assert(M===c.limit&&K===c.total,'dual objective');
    assert(equal(hard.map(score),c.hard)&&equal(soft.map(score),c.soft),'occupied scores');
    const supply=c.supply, den=sum(supply.map(z=>z[1]));
    assert(new Set(supply.map(z=>z[0])).size===supply.length&&supply.every(([m,n])=>legal.includes(m)&&Number.isSafeInteger(n)&&n>0),'primal supply');
    const degrees=v.map((_,i)=>sum(supply.map(([m,n])=>rows(m)[i]*n)));
    assert(Math.min(...degrees)*K===M*den,'matching primal');
    const activeLoss=dir.map(i=>[M-c.soft[i],M-c.hard[i]]);
    totals.push({directions:dir,score_max:M,coefficient_sum:K,tight_profiles:scores.filter(x=>x===M).length,mandatory_losses_soft_hard:activeLoss,incidence_optimum:[M,K],primal_total:den});
  }
  assert(patterns.length===8 && seen.size===32,'direction coverage');
  assert(totals[6].mandatory_losses_soft_hard.every(l=>l.every(x=>x>0)),'four equality exclusion');
  assert(totals[7].mandatory_losses_soft_hard.every(([s,h])=>s===0&&h===1),'five hard deficit');
  const assignments=new Set(), typedOptima={};
  for (const c of data.typed_patterns) {
    const digits=c.pattern;
    assert(digits.length===5&&digits.every(z=>Number.isInteger(z)&&z>=0&&z<=2),'representative profile');
    const orbit=new Set();
    for(const sign of [-1,1]) for(let j=0;j<5;j++)
      orbit.add(sum(digits.map((z,i)=>z*3**((5+j+sign*i)%5))));
    assert(c.id===Math.min(...orbit)&&!assignments.has(c.id),'orbit canonicality');
    for(const a of orbit) assignments.add(a);
    const types=digits.flatMap((z,i)=>z===0?[]:[z===1?soft[i]:hard[i]]);
    const row=m=>actualRows.map((_,i)=>bit(m,i)).concat(types.map(t=>+(0===(m&t))));
    const v=c.coefficients, K=sum(v);
    assert(v.length===11+types.length&&v.every(x=>Number.isSafeInteger(x)&&x>=0),'typed coefficients');
    const score=m=>sum(row(m).map((x,i)=>x*v[i]));
    const M=Math.max(...legal.map(score));
    assert(M===c.limit&&K===c.total&&equal(types.map(m=>M-score(m)),c.loss),'typed dual/deficits');
    const den=sum(c.supply.map(z=>z[1]));
    assert(new Set(c.supply.map(z=>z[0])).size===c.supply.length&&c.supply.every(([m,n])=>legal.includes(m)&&Number.isSafeInteger(n)&&n>0),'typed primal');
    const degrees=v.map((_,i)=>sum(c.supply.map(([m,n])=>row(m)[i]*n)));
    assert(Math.min(...degrees)*K===M*den,'typed primal/dual');
    typedOptima[M+'/'+K]=(typedOptima[M+'/'+K]??0)+1;
  }
  assert(data.typed_patterns.length===39&&assignments.size===243,'typed orbit cover');
  return {schema:data.schema,typed_orbits:data.typed_patterns.length,typed_assignments:assignments.size,typed_row_comparisons:103*data.typed_patterns.length,typed_optima:typedOptima,all_masks:2048,legal_masks:103,mark_dominated_masks:legal.length-residual.length,all_subsets:seen.size,comparison_count:103*patterns.length,patterns:totals};
}
const original = read('./verified-jin.json');
console.log(JSON.stringify(verify(original.data ?? original, read('./direction-witnesses.json')), null, 2));
