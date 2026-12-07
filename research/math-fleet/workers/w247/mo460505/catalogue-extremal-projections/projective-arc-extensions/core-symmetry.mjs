import assert from 'node:assert/strict';
import fs from 'node:fs';

function allAut(t){const n=t.length;let seed=[0,1,0];for(let x=0;x<n;x++)if(x!==0&&x!==1&&x!==t[0][1]){seed[2]=x;break;}const G=[];for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++){if(a===b||a===c||b===c||t[a][b]===c)continue;const map=new Int8Array(n).fill(-1),used=new Uint8Array(n),D=seed.slice();for(let i=0;i<3;i++){map[D[i]]=[a,b,c][i];used[map[D[i]]]=1;}let ok=true;for(let i=0;i<D.length&&ok;i++)for(let j=0;j<i;j++){const h=t[D[i]][D[j]],k=t[map[D[i]]][map[D[j]]];if(map[h]>=0){if(map[h]!==k){ok=false;break;}}else{if(used[k]){ok=false;break;}used[k]=1;map[h]=k;D.push(h);}}if(ok){if(D.length!==13)throw Error();G.push(Array.from(map));}}return G;}
function analyze(rows) {
  const table=Array.from({length:13},(_,i)=>Array.from({length:13},(_,j)=>i===j?i:-1));
  for(const [x,y,z] of rows) for(const [i,j,k] of [[x,y,z],[x,z,y],[y,z,x]]) {
    assert.equal(table[i][j],-1);table[i][j]=table[j][i]=k;
  }
  assert(table.every(r=>r.every(e=>e>=0)));
  const group=allAut(table);
  const edges=rows.flatMap((q,i)=>rows.flatMap((p,j)=>i>j && !q.some(v=>p.includes(v))?[[i,j]]:[]));
  assert.equal(edges.length,130);
  const lookup=new Map(rows.map((r,i)=>[r.slice().sort((a,b)=>a-b).join(','),i]));
  const involutions=[],thirdOrders=[];
  for(const g of group) {
    if(g.every((v,i)=>v===i))continue;
    const image=rows.map(r=>lookup.get(r.map(v=>g[v]).sort((a,b)=>a-b).join(',')));
    const vertices=rows.flatMap((_,i)=>image[i]===i?[i]:[]);
    const fixedEdges=edges.filter(([v,w])=>image[v]===v&&image[w]===w || image[v]===w&&image[w]===v);
    if(g.every((v,i)=>g[v]===i)) {
      const isolated=vertices.filter(v=>vertices.every(w=>v===w||rows[v].some(x=>rows[w].includes(x))));
      assert(isolated.length>0);assert.equal(fixedEdges.length,12);
      involutions.push({pointPermutation:g,fixedTriples:vertices,isolatedFixedTriples:isolated,fixedEdgeCount:fixedEdges.length});
    } else if(g.every((v,i)=>g[g[v]]===i)) {
      assert.equal(vertices.length,2);assert.equal(fixedEdges.length,1);
      thirdOrders.push({fixedTriples:vertices,fixedEdge:fixedEdges[0]});
    }
  }
  return {automorphismOrder:group.length,involutions,thirdOrders};
}
const rows=JSON.parse(fs.readFileSync(new URL('core-triples.json',import.meta.url),'utf8'));
const result=rows.map(analyze);
assert.equal(result[0].automorphismOrder,6);assert.equal(result[0].involutions.length,3);assert.equal(result[0].thirdOrders.length,2);
assert.equal(result[1].automorphismOrder,39);assert.equal(result[1].involutions.length,0);assert.equal(result[1].thirdOrders.length,26);
console.log(JSON.stringify(result));
