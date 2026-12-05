function buildCertificate(bound = 16) {
  const database = [];
  function vertices(mask) {
    const out = [];
    while (mask) {
      const bit = mask & -mask;
      out.push(31 - Math.clz32(bit));
      mask ^= bit;
    }
    return out;
  }
  function pack(path) {
    return (path.length === 8 ? 2 ** 40 : 0) +
      path.reduce((code, v, i) => code + v * 32 ** i, 0);
  }
  function witnesses(graph, start) {
    const paths = new Map();
    function visit(path, mask) {
      const last = path[path.length - 1];
      for (const v of vertices(graph[last] & ~mask)) {
        const extension = path.concat(v);
        if (extension.length === 4 || extension.length === 8) {
          const current = paths.get(v);
          if (!current || current.length > extension.length) paths.set(v, extension);
        }
        if (extension.length < 8) visit(extension, mask | (1 << v));
      }
    }
    visit([start], 1 << start);
    return paths;
  }
  function choices(eligible, need, unused) {
    const selections = [];
    function select(pos, left, mask) {
      if (left === 0 || pos === eligible.length) {
        if (left <= unused) selections.push([mask, left]);
        return;
      }
      select(pos + 1, left, mask);
      select(pos + 1, left - 1, mask | (1 << eligible[pos]));
    }
    select(0, need, 0);
    return selections;
  }
  function visit(graph) {
    const n = graph.length;
    let selected;
    for (let v = 0; v < n; v++) {
      const missing = 3 - vertices(graph[v]).length;
      if (missing <= 0) continue;
      const blocked = witnesses(graph, v);
      const absent = vertices(((1 << n) - 1) & ~graph[v] & ~(1 << v));
      const available = absent.filter(x => !blocked.has(x));
      const options = choices(available, missing, bound - n);
      if (!selected || options.length < selected.options.length) {
        const denials = absent.filter(x => blocked.has(x)).map(x => pack(blocked.get(x)));
        selected = {v, options, denials};
      }
      if (!options.length) break;
    }
    if (!selected) throw Error('Minimum-degree counterexample: ' + graph);
    const {v, options, denials} = selected;
    const edges = graph.flatMap((row, a) =>
      vertices(row).filter(b => a < b).map(b => [a,b]));
    const moves = [];
    for (const [old, fresh] of options) {
      const successor = graph.concat(Array(fresh).fill(0));
      let cycle;
      for (const x of vertices(old)) {
        if (!cycle) cycle = witnesses(successor, v).get(x);
        successor[v] |= 1 << x;
        successor[x] |= 1 << v;
      }
      for (let i = n; i < successor.length; i++) {
        successor[v] |= 1 << i;
        successor[i] |= 1 << v;
      }
      const action = cycle ? 2 * pack(cycle) + 1 : 2 * visit(successor);
      moves.push([graph[v] | old, action, 0]);
    }
    database.push([n, edges, v, denials, moves]);
    return database.length - 1;
  }
  const root = visit([0]);
  return {bound, minimum_degree:3, initial_graph:"single_vertex", root_index:root, database};
}

function quotientCertificate(packet) {
  const rows=packet.database;
  function vertexMasks(n,edges) {
    const adj=Array(n).fill(0);
    for (const [a,b] of edges) {adj[a] |= 1<<b; adj[b] |= 1<<a}
    return adj;
  }
  const masks=rows.map(r=>vertexMasks(r[0],r[1]));
  const bits=m=>{const out=[];while(m){const b=m&-m;out.push(31-Math.clz32(b));m^=b}return out};
  const pop=m=>{let c=0;while(m){c++;m&=m-1}return c};
  function signature(adj) {
    let labels=adj.map(pop),prior='',desc;
    for(let t=0;t<adj.length;t++) {
      desc=adj.map((v,i)=>labels[i]+'-'+bits(v).map(j=>labels[j]).sort((a,b)=>a-b).join(','));
      const names=[...new Set(desc)].sort(),rank=new Map(names.map((s,i)=>[s,i]));
      labels=desc.map(c=>rank.get(c));
      const stable=labels.join(',');if(stable===prior)break;prior=stable;
    }
    return adj.length+'/'+adj.map(pop).sort((a,b)=>a-b).join(',')+'/'+desc.slice().sort().join('|');
  }
  function findMap(small,big) {
    if(small.length>big.length)return null;
    const degrees=big.map(pop);
    const domains=small.map(m=>degrees.reduce((acc,d,i)=>d>=pop(m)?acc|(1<<i):acc,0));
    const map=Array(small.length).fill(-1);
    function extend(used) {
      let pivot=-1,size=100,options=0;
      for(let a=0;a<map.length;a++) if(map[a]<0) {
        let allowed=domains[a]&~used;
        for(const b of bits(small[a]))if(map[b]>=0)allowed &= big[map[b]];
        const count=pop(allowed);if(!count)return false;
        if(count<size){size=count;pivot=a;options=allowed}
      }
      if(pivot<0)return true;
      for(const j of bits(options)){map[pivot]=j;if(extend(used|(1<<j)))return true;map[pivot]=-1}
      return false;
    }
    return extend(0)?map:null;
  }
  const classes=new Map(),first=[],embeddings=[];
  for(let i=0;i<rows.length;i++){
    const sig=signature(masks[i]), group=classes.get(sig)||[];
    let found=false;
    for(const j of group){
      const names=findMap(masks[j],masks[i]);if(names){first[i]=j;embeddings[i]=names;found=true;break}
    }
    if(!found){group.push(i);classes.set(sig,group);first[i]=i;embeddings[i]=masks[i].map((_,j)=>j)}
  }
  function packNames(names){if(names.every((x,i)=>x===i))return 0;return names.reduce((n,x,i)=>n+(BigInt(x)<<(5n*BigInt(i))),0n).toString()}
  const used=new Set();
  function reachable(i){if(used.has(i))return;used.add(i);for(const [,act] of rows[i][4])if(act%2===0)reachable(first[act/2])}
  reachable(packet.root_index);
  const order=[...used].sort((a,b)=>a-b),rank=new Map(order.map((v,i)=>[v,i]));
  const out=order.map(i=>{const r=rows[i];return [...r.slice(0,4),r[4].map(([key,act])=>act%2?[key,act,0]:[key,2*rank.get(first[act/2]),packNames(embeddings[act/2])])]});
  return {...packet,root_index:out.length-1,database:out};
}

function minimizeCertificate(packet) {
  const rs=packet.database, bound=packet.bound;
  const bits=m=>{const xs=[];while(m){const b=m&-m;xs.push(31-Math.clz32(b));m^=b}return xs};
  const pop=m=>{let c=0;while(m){c++;m&=m-1}return c};
  function graph(n,edges) {
    const out=Array(n).fill(0);
    for(const [i,j] of edges){out[i]|=1<<j;out[j]|=1<<i}
    return out;
  }
  function extend(row,b) {
    const [n,edges,pivot]=row,fresh=3-pop(b),aa=graph(n+fresh,edges);
    for(let x of [...bits(b),...Array.from({length:fresh},(_,i)=>n+i)]) {
      aa[pivot]|=1<<x;aa[x]|=1<<pivot;
    }
    return aa;
  }
  const graphs=rs.map(r=>graph(r[0],r[1]));
  const heights=rs.map(()=>0);
  for(let i=0;i<rs.length;i++){
    for(const [,a] of rs[i][4])if(a%2===0)heights[i]=Math.max(heights[i],1+heights[a/2]);
  }
  function embed(small,big) {
    const ns=small.length,nb=big.length;
    if(ns>nb)return null;
    const sNeighbors=small.map(bits),sDegrees=small.map(pop),bDegrees=big.map(pop);
    const sSeq=sDegrees.slice().sort((x,y)=>y-x),bSeq=bDegrees.slice().sort((x,y)=>y-x);
    if(sSeq.some((d,i)=>d>bSeq[i]))return null;
    let cand=sDegrees.map(d=>bDegrees.reduce((m,b,i)=>b>=d?m|(1<<i):m,0));
    for(let round=0;round<4;round++){
      const next=cand.map((mask,v)=>bits(mask).reduce((m,x)=>sNeighbors[v].every(w=>(big[x]&cand[w])!==0)?m|(1<<x):m,0));
      if(next.some(m=>!m))return null;
      if(next.every((m,i)=>m===cand[i]))break;cand=next;
    }
    const map=Array(ns).fill(-1);let budget=650;
    function go(used) {
      if(--budget<0)return false;
      let pivot=-1,opts=0,best=Infinity;
      for(let v=0;v<ns;v++)if(map[v]<0){
        let m=cand[v]&~used;
        for(const w of sNeighbors[v])if(map[w]>=0)m&=big[map[w]];
        if(!m)return false;
        const priority=256*pop(m)-sDegrees[v];
        if(priority<best){best=priority;pivot=v;opts=m}
      }
      if(pivot<0)return true;
      for(let x of bits(opts)){map[pivot]=x;if(go(used|(1<<x)))return true}
      map[pivot]=-1;return false;
    }
    return go(0)?map:null;
  }
  const encode=map=>map.every((v,i)=>v===i)?0:map.reduce((c,v,i)=>c+(BigInt(v)<<(5n*BigInt(i))),0n).toString();
  const options=rs.map(r=>r[4].map(()=>[]));
  for(let i=0;i<rs.length;i++)for(let a=0;a<rs[i][4].length;a++){
    const [b,act,perm]=rs[i][4][a];if(act%2===1)continue;
    const target=act/2,big=extend(rs[i],b);
    options[i][a].push([target,perm]);
    for(let j=0;j<rs.length;j++){
      if(j===target||heights[j]>=heights[i]||rs[j][0]>big.length)continue;
      const map=embed(graphs[j],big);if(map)options[i][a].push([j,encode(map)]);
    }
  }
  const cost=Array(rs.length).fill(1),attract=Array(rs.length).fill(0);
  const preorder=Array.from(rs.keys()).sort((a,b)=>heights[a]-heights[b]);
  for(const i of preorder) {
    for(const op of options[i]) if(op.length) {
      for(const [j] of op)attract[j]++;
      cost[i]+=Math.min(...op.map(([j])=>cost[j]));
    }
  }
  const rankOptions=op=>op.slice().sort((a,b)=>(cost[a[0]]/(1+attract[a[0]]))-(cost[b[0]]/(1+attract[b[0]])));
  const selected=new Map();
  function visit(i){
    if(selected.has(i))return;
    const moves=rs[i][4].map(([b,act,perm],a)=>{
      if(act%2===1)return [b,act,perm];
      const alternatives=rankOptions(options[i][a]);
      const [j,p]=alternatives.find(x=>selected.has(x[0]))||alternatives[0];
      visit(j);return [b,2*j,p]
    });
    selected.set(i,moves);
  }
  visit(packet.root_index);
  const order=[...selected.keys()],ids=new Map(order.map((r,i)=>[r,i]));
  const out=order.map(i=>[...rs[i].slice(0,4),selected.get(i).map(([b,act,p])=>
    act%2?[b,act,p]:[b,2*ids.get(act/2),p])]);
  return {...packet,root_index:out.length-1,database:out};
}

function rowDeclarations(packet) {
  const pair = p => '('+p[0]+','+p[1]+')';
  const move = m => '('+m[0]+','+m[1]+','+m[2]+')';
  const list = xs => '['+xs.join(',')+']';
  const declarations=packet.database.map(([count,edges,pivot,denials,moves],i) =>
    'private def certRow'+i+' : QuotientRow :=\n  ⟨'+count+', '+
    list(edges.map(pair))+', '+pivot+', '+list(denials)+', '+list(moves.map(move))+'⟩');
  declarations.push('private def certificateRows : Array QuotientRow := #['+
    packet.database.map((_,i)=>'certRow'+i).join(',')+']');
  declarations.push('private def certificateDB (i : Nat) : QuotientRow := certificateRows.getD i default');
  return declarations.join('\n\n')+'\n';
}

function auditCertificate(packet) {
  const rows = packet.database;
  const {bound, root_index:root} = packet;
  if (bound !== 16 || packet.minimum_degree !== 3) throw Error('template mismatch');
  let totalPaths = 0, terminalRows = 0, cycleMoves = 0, references = 0;
  const require = (b,msg) => {if (!b) throw Error(msg)};
  const cycleBits = 2 ** 40;
  function readPath(code) {
    const length = code >= cycleBits ? 8 : 4;
    if (length === 8) code -= cycleBits;
    const word = Array.from({length}, () => {
      const v = code % 32;
      code = Math.floor(code / 32);
      return v;
    });
    require(code === 0, 'path overflow');
    return word;
  }
  function matrix(n,edges) {
    const a = Array.from({length:n}, () => Array(n).fill(false));
    for (const [i,j] of edges) {
      require(Number.isInteger(i) && Number.isInteger(j) && i >= 0 && i < j && j < n, 'edge range');
      require(!a[i][j], 'duplicate edge');
      a[i][j] = a[j][i] = true;
    }
    return a;
  }
  function pathOK(a,word) {
    return new Set(word).size === word.length && word.every(v => v >= 0 && v < a.length) &&
      word.slice(1).every((v,i) => a[word[i]][v]);
  }
  function idsIn(mask,n) {
    return Array.from({length:n}, (_,i)=>i).filter(i => (mask & (2**i)) !== 0);
  }
  const masksByOrder = Array.from({length:17},(_,n)=> {
    const masks=[0];
    for(let a=0;a<n;a++){masks.push(2**a);for(let b=0;b<a;b++){masks.push(2**a+2**b);
      for(let c=0;c<b;c++)masks.push(2**a+2**b+2**c)}}
    return masks;
  });
  for (let index=0; index < rows.length; index++) {
    const [n, edges, pivot, denials, moves] = rows[index], a = matrix(n,edges);
    require(0 <= pivot && pivot < n && n <= bound, 'bad pivot/order');
    const known = a[pivot].map((yes,i)=>yes?2**i:0).reduce((x,y)=>x+y, 0);
    require(idsIn(known,n).length < 3, 'nondeficient pivot');
    const forbidden = new Set();
    for (const code of denials) {
      const w = readPath(code);
      require(pathOK(a,w) && w[0] === pivot && !a[pivot][w.at(-1)], 'invalid exclusion');
      require(!forbidden.has(w.at(-1)), 'duplicate exclusion');
      forbidden.add(w.at(-1)); totalPaths++;
    }
    const table = new Map(moves.map(m=>[m[0],m]));
    require(table.size===moves.length, 'duplicate move');
    let legal = 0;
    for (const mask of masksByOrder[n]) {
      if ((mask & known) !== known) continue;
      const ids = idsIn(mask,n), fresh = 3-ids.length;
      if (ids.includes(pivot) || ids.some(v=>forbidden.has(v)) || fresh<0 || n+fresh>bound) continue;
      const m=table.get(mask);
      require(m !== undefined, 'uncovered choice');
      legal++;
      const ext = edges.map(e=>e.slice());
      for (const v of ids) if (!a[pivot][v]) ext.push([Math.min(v,pivot),Math.max(v,pivot)]);
      for (let j=0;j<fresh;j++) ext.push([pivot,n+j]);
      const aa=matrix(n+fresh,ext), aCode=m[1];
      if (aCode % 2 === 1) {
        const w=readPath((aCode-1)/2);
        require(pathOK(aa,w) && aa[w[0]][w.at(-1)], 'invalid closing cycle');
        cycleMoves++;
      } else {
        const target=aCode/2; require(0<=target && target<index,'forward reference');
        const [u,ee]=rows[target];
        let mapCode=BigInt(m[2]);
        const names = !mapCode ? Array.from({length:u},(_,i)=>i) :
          Array.from({length:u},()=>{const v=Number(mapCode%32n);mapCode/=32n;return v});
        require(mapCode===0n && new Set(names).size===u && names.every(v=>v<aa.length),'bad embedding');
        for (const [i,j] of ee) require(aa[names[i]][names[j]],'missing embedded edge');
        references++;
      }
    }
    require(legal===table.size,'extraneous choices');
    if (!legal) terminalRows++;
  }
  const [n,edges]=rows[root];
  require(root===rows.length-1 && n===1 && edges.length===0, 'root is not a single vertex');
  return {rows:rows.length, terminal_rows:terminalRows, denied_edges:totalPaths, cycle_moves:cycleMoves,
    backward_references:references, root_is_one_vertex:true};
}

function parseLeanRows(text) {
  const rows=[];
  const definitions = /private def certRow(\d+) : QuotientRow :=\n  ⟨([^⟩]+)⟩/g;
  let match;
  while ((match=definitions.exec(text))) {
    if (Number(match[1]) !== rows.length) throw Error('row order');
    const source='('+match[2]+')';
    let pos=0;
    function skip(){while(source[pos]===' ')pos++}
    function value(){
      skip();
      const ch=source[pos];
      if(ch==='(' || ch==='['){
        const end=ch==='('?')':']',result=[];
        pos++; skip();
        if(source[pos]===end){pos++;return result}
        while(true){
          result.push(value());skip();
          if(source[pos]===end){pos++;break}
          if(source[pos++]!==',')throw Error('invalid separator at '+pos);
        }
        return result;
      }
      const begin=pos;
      while(pos<source.length && source[pos]>='0' && source[pos]<='9')pos++;
      if(begin===pos)throw Error('invalid natural at '+pos);
      const integer=BigInt(source.slice(begin,pos));
      return integer>BigInt(Number.MAX_SAFE_INTEGER)?integer.toString():Number(integer);
    }
    const row=value();if(pos!==source.length||row.length!==5)throw Error('invalid constructor');
    rows.push(row);
  }
  const array=/private def certificateRows : Array QuotientRow := #\[([^\]]*)\]/.exec(text);
  if(!array)throw Error('missing database');
  const entries=array[1].split(',');
  if(entries.length!==rows.length || entries.some((v,i)=>v!=='certRow'+i))throw Error('row array order');
  if(!text.includes('private def certificateDB (i : Nat) : QuotientRow := certificateRows.getD i default'))
    throw Error('unknown lookup');
  return {bound:16,minimum_degree:3,root_index:rows.length-1,database:rows};
}

const fs = require('node:fs');
const path = require('node:path');
const {createHash} = require('node:crypto');
if (process.argv[2] === '--read-lean') {
  const bytes = fs.readFileSync(process.argv[3]);
  const source = bytes.toString('utf8');
  const table = parseLeanRows(source);
  const report = {source_sha256:createHash('sha256').update(bytes).digest('hex'),
    source_bytes:bytes.length,...auditCertificate(table), negative_controls:{}};
  for (const [name,mutate] of Object.entries({
    missing_branch: row => {row[4]=[]},
    self_reference: row => {row[4][0][1]=2*table.root_index},
    repeated_vertex_cycle: row => {row[4][0][1]=1}
  })) {
    const changed=structuredClone(table);
    mutate(changed.database[changed.root_index]);
    try {auditCertificate(changed)}
    catch(e) {report.negative_controls[name]=e.message; continue}
    throw Error('accepted corrupted root: '+name);
  }
  console.log(JSON.stringify(report,null,2));
  return;
}
const dest=process.argv[2] || 'single-vertex-output';
fs.mkdirSync(dest,{recursive:true});
const raw=buildCertificate(16);
const iso=quotientCertificate(raw);
const p=minimizeCertificate(iso);
for(const row of p.database) {
  if(row[4].length)continue;
  const [n,edges,v,denials]=row;
  const d=edges.filter(e=>e.includes(v)).length;
  row[3]=denials.sort((a,b)=>a-b).slice(0,(n-1-d)+(p.bound-n)-(3-d)+1);
}
const sha=data=>createHash('sha256').update(data).digest('hex');
const render=p=>JSON.stringify(p)+'\n';
const lean=rowDeclarations(p);
const report={
  raw: {sha256:sha(render(raw)),...auditCertificate(raw)},
  quotient: {sha256:sha(render(iso)),...auditCertificate(iso)},
  minimal: {sha256:sha(render(p)),...auditCertificate(p)},
  from_lean: {sha256:sha(lean),...auditCertificate(parseLeanRows(lean))},
  lean_kernel_status:'semantics and complete theorem not checked'
};
fs.writeFileSync(path.join(dest,'single16.json'),render(p));
fs.writeFileSync(path.join(dest,'Rows.lean.inc'),lean);
fs.writeFileSync(path.join(dest,'replay.json'),JSON.stringify(report,null,2)+'\n');
process.stdout.write(JSON.stringify(report,null,2)+'\n');
