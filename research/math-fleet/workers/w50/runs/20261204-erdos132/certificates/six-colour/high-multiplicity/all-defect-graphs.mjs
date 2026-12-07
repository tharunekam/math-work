function buildDefectGraphs(maxEdges, maxVertices) {
  // Canonicalize connected components alone. A matching never needs a factorial
  // search over indistinguishable isolated edges.
  function orders(items, prefix, use) {
    if (!items.length) { use(prefix); return; }
    for (let i=0; i<items.length; i++) {
      orders(items.slice(0,i).concat(items.slice(i+1)), prefix.concat(items[i]), use);
    }
  }
  function component(n, edges) {
    const matrix = Array.from({length:n}, () => Array(n).fill(false));
    for (const [u,v] of edges) matrix[u][v] = matrix[v][u] = true;
    const sites = Array.from({length:n}, (_,i) => i);
    const degree = matrix.map(row => row.filter(Boolean).length);
    let allowed = true;
    for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) {
      const common = sites.filter(v => matrix[i][v] && matrix[j][v]);
      if (common.length > 2) allowed = false;
      if (common.length === 2 && matrix[i][j] && matrix[common[0]][common[1]]) allowed = false;
    }
    const groups = [...new Set(degree)].sort((a,b) => b-a)
      .map(d => sites.filter(v => degree[v] === d));
    let best, automorphisms = 0;
    function visit(index, order) {
      if (index < groups.length) {
        orders(groups[index], [], p => visit(index+1, order.concat(p)));
        return;
      }
      let word = '';
      for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) word += matrix[order[i]][order[j]] ? '1' : '0';
      if (best === undefined || word < best) { best = word; automorphisms = 1; }
      else if (word === best) automorphisms++;
    }
    visit(0, []);
    const canonical = [];
    let index=0;
    for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) if (best[index++] === '1') canonical.push([i,j]);
    return {key:n+'v'+best, t:n, edges:canonical, allowed, automorphisms};
  }
  const byEdges=Array.from({length:maxEdges+1}, () => new Map());
  const base=component(2, [[0,1]]);
  byEdges[1].set(base.key, base);
  for (let k=2; k<=maxEdges; k++) for (const previous of byEdges[k-1].values()) {
    const {t,edges}=previous;
    const pairs=new Set(edges.map(([u,v]) => u+','+v));
    for (let u=0; u<t; u++) for (let v=u+1; v<=t; v++) {
      if ((v===t && t===maxVertices) || pairs.has(u+','+v)) continue;
      const next=component(Math.max(t,v+1), edges.concat([[u,v]]));
      if (next) byEdges[k].set(next.key,next);
    }
  }
  const pieces=byEdges.flatMap(bucket => [...bucket.values()]);
  pieces.sort((a,b) => a.edges.length-b.edges.length || a.key.localeCompare(b.key));
  const graphs=Array.from({length:maxEdges+1}, () => []);
  function combine(start, parts, vertices, usedEdges) {
    if (parts.length) {
      const edges=[];
      let offset=0;
      for (const part of parts) {
        for (const [u,v] of part.edges) edges.push([offset+u,offset+v]);
        offset+=part.t;
      }
      const repeats = new Map();
      let automorphisms=1;
      for (const part of parts) {
        const count=(repeats.get(part.key) || 0)+1;
        repeats.set(part.key,count);
        automorphisms *= count*part.automorphisms;
      }
      graphs[usedEdges].push({
        name:usedEdges+'e-'+vertices+'v-'+parts.map(g => g.key).join('_'), t:vertices, edges, automorphisms, allowed:parts.every(part => part.allowed)
      });
    }
    for (let i=start; i<pieces.length; i++) {
      const next=pieces[i], k=usedEdges+next.edges.length;
      if (k>maxEdges) break;
      if (vertices+next.t<=maxVertices) combine(i,parts.concat(next),vertices+next.t,k);
    }
  }
  combine(0,[],0,0);
  return graphs;
}

function auditGraphs(graphs, maxVertices) {
  function binomial(n,k) {
    if (k<0 || k>n) return 0n;
    let count=1n;
    for (let i=0; i<k; i++) count=count*BigInt(n-i)/BigInt(i+1);
    return count;
  }
  function factorial(n) {
    let ans=1n;
    for (let i=2; i<=n; i++) ans*=BigInt(i);
    return ans;
  }
  const records=[];
  for (let k=1; k<graphs.length; k++) for (let t=2; t<=maxVertices; t++) {
    const types=graphs[k].filter(g => g.t===t);
    if (new Set(types.map(g => g.name)).size!==types.length) throw Error('Duplicate type');
    let labelled=0n, eligible=0n, expected=0n;
    for (const g of types) {
      if (factorial(t)%BigInt(g.automorphisms)) throw Error('Symmetry order');
      const size=factorial(t)/BigInt(g.automorphisms);
      labelled+=size;
      if (g.allowed) eligible+=size;
    }
    for (let removed=0; removed<=t; removed++) {
      const v=t-removed, slots=v*(v-1)/2;
      expected+=(removed%2 ? -1n : 1n)*binomial(t,removed)*binomial(slots,k);
    }
    if (expected!==labelled) throw Error('Labelled enumeration mismatch at '+k+','+t);
    records.push({edges:k, endpoints:t, graphTypes:types.length, eligibleTypes:types.filter(g=>g.allowed).length,
      labelled:String(labelled), eligibleLabelled:String(eligible), expectedLabelled:String(expected)});
  }
  return records;
}

const graphs=buildDefectGraphs(7,12);
const rows=auditGraphs(graphs,12);
console.log(JSON.stringify(process.argv.includes('--graphs') ? graphs : rows,null,2));
