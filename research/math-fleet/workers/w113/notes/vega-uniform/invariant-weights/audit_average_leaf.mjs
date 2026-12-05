import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function checkAverage(nodes) {
  let next=0, leaves=0, corners=0, pivotBounds=0, equalityCorners=0;
  const masks=[368,428], pivots=[9,10], orbits=[0,1,1,0,2,3,3,1,3,3,1,0,0];
  function walk(vertices, den) {
    const [tag,i,j]=nodes[next++];
    if (tag==='S') {
      if (!(0<=i && i<j && j<4)) throw Error('invalid edge');
      const base=vertices.map(v=>v.map(x=>2n*x));
      const mid=vertices[i].map((x,k)=>x+vertices[j][k]);
      for (const replace of [i,j]) {
        const child=[...base]; child[replace]=mid; walk(child,2n*den);
      }
    } else if (tag==='A') {
      leaves++;
      for (const w of vertices) {
        const [a,b,c,d]=w;
        if (4n*a+4n*b+c+4n*d!==den || w.some(x=>x<0n)) throw Error('simplex');
        const R=[den-2n*(c+3n*d),den-2n*(a+2n*b+2n*d)];
        masks.forEach((m,k)=>{
          let full=0n;
          for(let q=0;q<13;q++) if(m>>q&1) full+=w[orbits[q]];
          if((m>>pivots[k]&1) || R[k]!==den-2n*full ||
             R[k]<0n || R[k]>2n*w[orbits[pivots[k]]]) throw Error('pivot');
          pivotBounds+=2;
        });
        // Costs are normalized by 2*den^2; this identity clears 800*den^2.
        const p=d*(den-2n*c-4n*d), q=d*(den-2n*a-2n*b-4n*d);
        if (80n*p+320n*q!==15n*den*den-15n*(8n*d-den)**2n)
          throw Error('weighted average cost');
        if(8n*d===den && 10n*c===den && 10n*(a+b)===den) equalityCorners++;
        corners++;
      }
    } else if (!['I','P','T'].includes(tag)) throw Error('unexpected leaf');
  }
  walk([[1n,0n,0n,0n],[0n,1n,0n,0n],[0n,0n,4n,0n],[0n,0n,0n,1n]],4n);
  if(next!==nodes.length||leaves!==530||corners!==2120) throw Error('incomplete traversal');
  return {tree_nodes:next,average_leaves:leaves,corner_occurrences:corners,
    signed_pivot_inequalities:pivotBounds,weighted_cost_identities:corners,
    equality_line_corner_occurrences:equalityCorners};
}

const [tree,source]=process.argv.slice(2);
const digest=b=>createHash('sha256').update(b).digest('hex');
const bytes=readFileSync(tree);
console.log(JSON.stringify({...checkAverage(JSON.parse(bytes)),subdivision_sha256:digest(bytes),
  source_sha256:digest(readFileSync(source))},null,2));
