import {writeFileSync} from 'node:fs';
import {auditEndpoints, checkAdmissible} from './independent.mjs';

const doubleCheck=process.argv.includes('--audit');

function population(mask) {
  let count=0;
  while(mask) { mask &= mask-1; count++; }
  return count;
}

function edge(rows, u, v) {
  rows[u] |= 1 << v;
  rows[v] |= 1 << u;
}

// Each retained list is obtained by reversal or one Pósa rotation.
// Stopping after 512 lists still supplies genuine endpoints of longest paths.
function rotatedEnds(rows, counters) {
  const initial=rows.map((_,i)=>i), paths=[initial,initial.slice().reverse()];
  const known=new Set(paths.map(path=>path.join(',')));
  let ends=0;
  function retain(path) {
    const key=path.join(',');
    if(known.size<512 && !known.has(key)) {
      known.add(key);
      paths.push(path);
    }
  }
  for(let i=0;i<paths.length;i++) {
    const path=paths[i], last=path.at(-1);
    if(doubleCheck)auditEndpoints(rows,path);
    ends |= 1<<last;
    for(let j=0;j<path.length-2;j++) {
      if(!(rows[last] & (1<<path[j])))continue;
      const rotated=path.slice(0,j+1).concat(path.slice(j+1).reverse());
      retain(rotated);
      retain(rotated.slice().reverse());
    }
  }
  counters.rotated_paths+=paths.length;
  counters.maximum_rotations=Math.max(counters.maximum_rotations,paths.length);
  return ends;
}

// Adding u--v closes a forbidden cycle if there is already a simple
// u--v path with 3, 7, or 15 edges. Existing edges and loops are excluded.
function available(rows, u) {
  const order=rows.length;
  let targets=((1<<order)-1) & ~((1<<u)|rows[u]);
  function removeEnds(vertex,used,left) {
    let next=rows[vertex]&~used;
    if(left===1) { targets &= ~next; return; }
    while(next && targets) {
      const bit=next & -next;
      next-=bit;
      removeEnds(31-Math.clz32(bit),used|bit,left-1);
    }
  }
  for(const length of [3,7,15]) {
    if(order>length && targets)removeEnds(u,1<<u,length);
  }
  if(doubleCheck)checkAdmissible(rows,u,targets);
  return targets;
}

function inspect(order, minimal, budget) {
  const root=Array(order).fill(0);
  for(let x=1;x<order;x++)edge(root,x-1,x);
  const prior=new Set();
  const stats={nodes:0,priors:0,broken:0,end_scans:0,rotated_paths:0,
               stable:0,farthest:0,maximum_rotations:0};
  let unresolved=null;
  function visit(rows, exception, depth) {
    if(stats.nodes>=budget || unresolved)return;
    const key=rows.join(',')+';'+exception;
    if(prior.has(key)) { stats.priors++; return; }
    prior.add(key);
    stats.nodes++;
    stats.farthest=Math.max(stats.farthest,depth);
    const degrees=rows.map(population);
    const high=degrees.reduce((mask,d,v)=>d>=4?mask|(1<<v):mask,0);
    if(minimal && rows.some((r,v)=>degrees[v]>=4 && (r&high))) {
      stats.broken++;
      return;
    }
    let ends=rotatedEnds(rows,stats), best=null;
    while(ends) {
      const bit=ends & -ends, u=31-Math.clz32(bit);
      ends-=bit;
      const d=degrees[u];
      if(d>=3 || (d>=2 && (exception&bit)))continue;
      stats.end_scans++;
      let candidates=available(rows,u);
      let mayMark=d===2 && !(exception&bit) && population(exception)<2;
      if(minimal) {
        // A recorded degree-two vertex is saturated. The two actual marks
        // are nonadjacent, their neighbors have degree at most three, and
        // two vertices of degree at least four cannot share an edge.
        candidates &= ~exception;
        for(let v=0;v<order;v++) {
          if(degrees[v]>=3 && (rows[v]&(high|exception)))candidates &= ~(1<<v);
        }
        if(rows[u]&(high|exception))mayMark=false;
      }
      const choices=population(candidates)+Number(mayMark);
      if(choices===0) { stats.broken++; return; }
      if(!best || choices<best.choices)best={u,bit,candidates,mayMark,choices};
    }
    if(!best) {
      stats.stable++;
      unresolved={rows:rows.slice(),marked_degree_two:exception,degree:degrees,
                  endpoints:rotatedEnds(rows,stats)};
      return;
    }
    if(best.mayMark)visit(rows,exception|best.bit,depth+1);
    for(let options=best.candidates;options && !unresolved && stats.nodes<budget;) {
      const bit=options & -options;
      options-=bit;
      const child=rows.slice();
      edge(child,best.u,31-Math.clz32(bit));
      visit(child,exception,depth+1);
    }
  }
  visit(root,0,0);
  return {order,minimal,fully_closed:stats.nodes<budget && !unresolved,stats,unresolved};
}

const results=[];
for(const [minimal,firstUnresolved] of [[false,15],[true,17]]) {
  for(let n=3;n<=firstUnresolved;n++) {
    const outcome=inspect(n,minimal,90000);
    if((n<firstUnresolved)!==outcome.fully_closed)throw Error('unexpected closure at '+n);
    results.push(outcome);
  }
}
const output=JSON.stringify(results,null,2)+'\n';
const outputPath=process.argv.slice(2).find(x=>x!=='--audit');
if(outputPath)writeFileSync(outputPath,output);
else process.stdout.write(output);
