# Native residue-graph check (2026-12-09)

Runtime: Node.js v22.16.0. Command: inline Node program executed with `node -`.

```js
const F=[0,1,2]; const pts=[];
for(const x of F) for(const y of F) pts.push([x,y]);
const mod=x=>((x%3)+3)%3;
const q=([x,y])=>mod(x*x+y*y);
for(const c of [1,2]) {
  const lines=[];
  const directions=c===1?[[1,0],[0,1]]:[[1,1],[1,2]];
  for(const [a,b] of directions) for(const p of pts) {
    const line=[0,1,2].map(t=>[mod(p[0]+t*a),mod(p[1]+t*b)]);
    const key=line.map(z=>z.join(',')).sort().join('|');
    if(!lines.some(L=>L.key===key)) lines.push({key,line});
  }
  let edges=0, bad=0;
  const memberships=new Map(pts.map(p=>[p.join(','),0]));
  for(const L of lines) for(const p of L.line)
    memberships.set(p.join(','),memberships.get(p.join(','))+1);
  for(let i=0;i<pts.length;i++) for(let j=i+1;j<pts.length;j++) {
    const d=[mod(pts[i][0]-pts[j][0]),mod(pts[i][1]-pts[j][1])];
    if(q(d)===c) {
      edges++;
      const count=lines.filter(L=>
        L.line.some(p=>p[0]===pts[i][0]&&p[1]===pts[i][1]) &&
        L.line.some(p=>p[0]===pts[j][0]&&p[1]===pts[j][1])).length;
      if(count!==1) bad++;
    }
  }
  console.log(JSON.stringify({q:c,lines:lines.length,edges,edgeUniqueLineFailures:bad,vertexLineMemberships:[...new Set(memberships.values())],allVerticesExactlyTwo:[...memberships.values()].every(x=>x===2)}));
}
```

Observed stdout:
```json
{"q":1,"lines":6,"edges":18,"edgeUniqueLineFailures":0,"vertexLineMemberships":[2],"allVerticesExactlyTwo":true}
{"q":2,"lines":6,"edges":18,"edgeUniqueLineFailures":0,"vertexLineMemberships":[2],"allVerticesExactlyTwo":true}
```

Exit status: 0. This verifies finite F3^2 incidence bookkeeping only; it is not a geometry/Lean proof and does not verify the missing global multiplicity inequality.