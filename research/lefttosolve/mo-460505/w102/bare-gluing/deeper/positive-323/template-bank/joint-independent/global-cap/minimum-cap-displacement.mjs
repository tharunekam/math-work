#!/usr/bin/env node
import { readFileSync } from 'node:fs';
function minimumDisplacement(root, packing) {
  const fieldSize = 2187;
  const source = root.sample_record;
  const encode = v => v.reduce((n, digit) => 3 * n + digit, 0);
  function add(u, v) {
    let result = 0;
    for (let p = 1; p < fieldSize; p *= 3) {
      result += ((u + v) % 3) * p;
      u = Math.floor(u / 3);
      v = Math.floor(v / 3);
    }
    return result;
  }
  const neg = Array.from({length: fieldSize}, (_, x) => add(x,x));
  const pg = x => Math.min(x, neg[x]);
  const sub = (u,v) => add(u,neg[v]);
  function line(u,v) { return new Set([u,v,pg(add(u,v)),pg(sub(u,v))]); }
  function count(x) { let n=0; while (x) { x &= x-1n; n++; } return n; }
  const sets = new Map(), chosen = packing.best.selected;
  if (chosen.length !== 36 || new Set(chosen.map(h=>h.orbit)).size!==36)
    throw Error('The signed input must cover the 36 original supports');
  for (const row of chosen) {
    const id=row.orbit, [i,j,k]=source.specification[id];
    const p=[i,j,k].map((idx,z)=>encode([...source.rows[idx],(source.phases[idx]+(z===2?1:0))%3]));
    const t=add(p[0],add(p[1],p[2])), h=pg(t);
    const arms=new Set([pg(sub(p[0],p[1])),pg(sub(p[0],p[2])),pg(sub(p[1],p[2]))]);
    const v=row.v,a=row.a, H=new Set([h,...arms,a]);
    for (const u of [h,...arms]) for(const w of line(u,a)) H.add(w);
    const A=line(a,h); A.delete(a);
    const B=line(a,v); B.delete(v);
    const short=[...H].filter(u=>!arms.has(u)&&!A.has(u)&&!B.has(u));
    if(short.length!==4 || H.size!==13) throw Error('Invalid local host');
    for(const u of short) sets.set(u,(sets.get(u)??0n)|(1n<<BigInt(id)));
  }
  const S=[...new Set([1,...sets.keys()])].sort((a,b)=>a-b);
  const triples=[];
  for(let i=0;i<S.length;i++) for(let j=i+1;j<S.length;j++)
    for(let k=j+1;k<S.length;k++) if(line(S[i],S[j]).has(S[k])) triples.push([S[i],S[j],S[k]]);
  if(JSON.stringify(triples)!==JSON.stringify(packing.best.all_collinear_short_triples))
    throw Error('Physical collinear triples disagree');
  const clauses=triples.map(row=>row.filter(u=>u!==1).map(u=>sets.get(u)));
  // To lose a currently forced short, all selected hosts which prescribe it
  // must be replaced. Direction 1 is permanently short in the rooted model.
  function bounded(budget) {
    const visited=new Set(); let solution=null, branches=0;
    function visit(T) {
      if(count(T)>budget || visited.has(T)) return false;
      visited.add(T);
      const pending=clauses.filter(choices=>!choices.some(mask=>(mask&T)===mask));
      if(!pending.length) {solution=T;return true;}
      let best=null, score=-1;
      for(const c of pending) {
        const children=[...new Set(c.map(q=>T|q))].filter(q=>count(q)<=budget);
        if(!children.length) return false;
        const quality=100*(3-children.length)+Math.min(...children.map(count));
        if(quality>score){score=quality;best=children;}
      }
      best.sort((x,y)=>pending.filter(c=>c.some(m=>(m&y)===m)).length-pending.filter(c=>c.some(m=>(m&x)===m)).length);
      for(const next of best){branches++;if(visit(next))return true;}
      return false;
    }
    const feasible=visit(0n);
    return {budget,feasible,unique_states:visited.size,closed_branches:branches,example:solution===null?null:Array.from({length:36},(_,i)=>i).filter(i=>solution&(1n<<BigInt(i)))};
  }
  const tests=[];
  for(let k=0;k<=36;k++){const check=bounded(k);tests.push(check);if(check.feasible)break;}
  const witness=tests.at(-1).example;
  const removed=new Set(witness);const live=S.filter(u=>u===1||Array.from({length:36},(_,z)=>z).some(i=>(sets.get(u)&(1n<<BigInt(i)))&&!removed.has(i)));
  const surviving=new Set(live);
  if(triples.some(tri=>tri.every(u=>surviving.has(u))))throw Error('Invalid replacement witness');
  return {sample:323,signed_hosts:36,initial_short_directions:S.length,old_collinear_triples:triples.length,
    minimum_original_placements_requiring_replacement:witness.length,one_minimum_set_of_orbits:witness,
    shorts_forced_after_these_removals:live,cap_on_remaining_forced_shorts:true,
    exhaustive_budget_search:tests,all_host_short_incidences:S.map(u=>[u,Array.from({length:36},(_,i)=>i).filter(i=>(sets.get(u)??0n)&(1n<<BigInt(i)))]),
    interpretation:'Exact minimum removals needed to break all collinear triples of the current forced short directions. No replacement host is thereby constructed.',
    ambient_completion_proved:false};
}
const [corpusPath, packingPath] = process.argv.slice(2);
const read = p => JSON.parse(readFileSync(p, 'utf8'));
console.log(JSON.stringify(minimumDisplacement(read(corpusPath), read(packingPath))));
