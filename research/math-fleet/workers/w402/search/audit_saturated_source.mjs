import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";

// Replay the witnesses directly from the literals of a SaturatedLocal certificate.
// No Python row, search routine, reference decoding, or Lean evaluator is shared.
function numericWords(source) {
  const read = name => {
    const pattern = new RegExp("private def "+name+" : Array \\(ℕ × ℕ\\) := #\\[([^\\]]+)\\]");
    const match = source.match(pattern);
    if (!match) throw Error("missing array "+name);
    const pairs = [...match[1].matchAll(/\((\d+),(0x[0-9a-f]+|\d+)\)/g)];
    if (match[1].replace(/\((\d+),(0x[0-9a-f]+|\d+)\)/g,"").replace(/[\s,]/g,"")) throw Error("invalid integer pair");
    return pairs.map(m=>[Number(m[1]),BigInt(m[2])]);
  };
  const items = read("itemTree"), offsets = read("offsetTree"), blocks = read("digitBlocks");
  const groupSize = Number(source.match(/let block := digitBlocks\[i\/(\d+)\]/)[1]);
  const alpha = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const words = [];
  for (const [block,[count,initial]] of blocks.entries()) {
    let bits = initial;
    function next(tree,alphabet) {
      let node=0;
      for(let i=0;i<32;i++) {
        if(!tree[node])throw Error("missing prefix branch");
        const target = Number(tree[node][Number(bits&1n)]);bits >>= 1n;
        if(target < alphabet) return target;
        node=target-alphabet;
      }
      throw Error("prefix too long");
    }
    const symbols=[];
    for(let t=0;t<count;t++) {
      const symbol=next(items,321);
      if(symbol<65)symbols.push(symbol);
      else {
        const width=next(offsets,20),scale=1n<<BigInt(width);
        const distance=Number(scale+(bits&(scale-1n)));bits >>= BigInt(width);
        if(distance>symbols.length)throw Error("backreference exceeds history");
        for(let k=0;k<symbol-62;k++)symbols.push(symbols[symbols.length-distance]);
      }
    }
    if(bits!==0n)throw Error("unconsumed block bits");
    let cell="", rowCount=0;
    for(const s of symbols) {
      if(s===64){if(!cell.length)throw Error("empty certificate row");words.push(cell);rowCount++;cell="";}
      else cell+=alpha[s];
    }
    if(cell.length || rowCount>groupSize || (block+1<blocks.length&&rowCount!==groupSize))throw Error("invalid block extent");
  }
  return Array.from({length:Math.ceil(words.length/32)},(_,k)=>words.slice(32*k,32*k+32));
}

export function auditLean(source, supplied = {}) {
  const required=(ok,why)=>{ if(!ok) throw Error(why); };
  const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const banks=supplied.banks ?? [];
  for (const match of source.matchAll(/private def bank(\d+) : Array String := #\[([^\]]*)\]/g)) {
    required(+match[1]===banks.length,"nonconsecutive data banks");
    const cells=[...match[2].matchAll(/"([A-Za-z0-9+/]+)"/g)].map(x=>x[1]);
    required(cells.length>0 && cells.length<=32,"unexpected bank extent");
    banks.push(cells);
  }
  if (banks.length === 0 && source.includes('private def itemTree')) banks.push(...numericWords(source));
  if (banks.length === 0) {
    const joined=source.match(/private def cells : Array String := #\[([^\]]+)\]/);
    required(joined,"missing row banks");
    for(const q of joined[1].matchAll(/"([A-Za-z0-9+/.]+)"/g)) {
      const chunk=q[1].split(".");required(chunk.length>0&&chunk.length<=32,"joined bank size");banks.push(chunk);
    }
  }
  const basesText=source.match(/private def bases : Array [^:]+ := #\[([\s\S]*?)\]/);
  required(basesText,"missing graph basis array");
  const bases=[...basesText[1].matchAll(/0x[0-9a-f]+/g)].map(x=>BigInt(x[0]));
  const tag=source.match(/namespace (?:W402|Erdos64BoundedCycles)\.(?:LocalDistance(\d+)|EarDistance(\d+)Mask(\d+))/);
  required(tag, "missing certificate namespace");
  const d=+(tag[1]??tag[2]), ear=tag[3]===undefined?null:+tag[3];
  const conclusion=source.match(/(?:local|ear)_search_conclude \(total := (\d+)\) \(root := (\d+)\)/);
  required(conclusion, "missing certificate conclusion");
  const total=+conclusion[1], root=+conclusion[2];
  const rootNames=JSON.parse(source.match(/(?:near|near seed) db witness (\[[,\d]+\])/)[1]);
  const automatic=supplied.automatic ?? source.includes("decodeAutomaticBits 21 i");
  const rankless=supplied.rankless || automatic || source.includes("decodeRanklessBits 21 i") || source.includes("decodeRanklessCell 21 i (bases[k]?.getD 0) text");
  required(rankless || source.includes("decodeSaturatedCell 21 i (bases[k]?.getD 0) text"),"unexpected checker call");
  required(banks.length===bases.length&&banks.flat().length===total,"cell count");
  const rows=[], tally={};
  let currentNeighbor=0;
  const listVisits={indexed:0,sequential:0};
  let hostMask=0n;
  const maskWork={identity:0,embeddings:0,selected_image_edges:0,original_image_log_halvings:0,low_edges:0,path_choices:0,path_log_halvings:0};
  const vertexWork = {rings: 0, ring_vertices: 0, pairwise_comparisons: 0, embedding_labels: 0,
    label_lookups: 0, linked_list_visits: 0};
  const table = Array(211).fill(0);
  for (let i = 0, residue = 1; i < 210; i++, residue = 2 * residue % 211) table[residue] = i;
  const coordinates=[];
  if (supplied.checkMaskActions) for (let v=1;v<21;v++) for(let u=0;u<v;u++) coordinates.push([v,u]);
  let checkedPairs = 0, comparisons = 0, measure = null; const effort={neighborhood_list_pair_comparisons:0,neighborhood_mask_bit_tests:0,rank_range_candidates:0,rank_neighbor_candidates:0,rank_steps:0};
  if (supplied.sharedLayers) Object.assign(effort, {
    original_reachability_vertex_visits: 0, shared_reachability_vertex_visits: 0, reversed_path_nodes: 0,
  });
  const add=k=>{
    tally[k]=(tally[k]||0)+1;
    if(k!=="root_embedding")
      listVisits.indexed+=(currentNeighbor+1)*
        (["degree_overflow","full_neighbor","shorter_walk"].includes(k)?1:2);
  };
  const nat=(x,lo,hi)=>Number.isInteger(x)&&lo<=x&&x<hi;
  const sequence=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(x>>i)&1);
  function verifyCopy(host,labels,child,limit,identity) {
    if (limit < total && supplied.checkDeletionHint) {
      const closure = supplied.checkDeletionHint(limit,currentNeighbor,host);
      if (closure !== null) {
        required(closure === "adjacent_high" || closure === "proper_deletion" || closure === "degree_propagation", "unexpected graph closure");
        add(closure);
        return;
      }
    }
    required(nat(child,0,limit),"reference must decrease");
    const target=rows[child];
    if (limit < total) supplied.onReference?.(limit,child,host.length,host);
    if (limit < total && !identity) supplied.onEmbedding?.(limit,child,host,labels,target.edges);
    if(identity) required(host.length===target.order,"identity order");
    required(labels.length===target.order&&labels[0]===0&&labels[1]===1,"marked image");
    required(new Set(labels).size===labels.length&&labels.every(v=>nat(v,0,host.length)),"injective image");
    for(const [u,v] of target.edges){ required((host[labels[u]]>>labels[v])&1,"subgraph edge"); if(measure)measure(labels[v],labels[u]); }
    if (supplied.checkMaskActions && limit < total) {
      if (identity) {
        required((target.graphMask & hostMask) === target.graphMask, "identity edge subset");
        maskWork.identity++;
      } else {
        let packedNames = 0n;
        if (supplied.checkVertexLists) {
          let seenNames = 0n;
          for (let ix = labels.length-1; ix >= 0; ix--) {
            const value = BigInt(labels[ix]);
            required(value < 32n && !(seenNames & (1n << value)), "bounded distinct embedding");
            seenNames |= 1n << value;
            packedNames = (packedNames << 5n) | value;
          }
          vertexWork.embedding_labels += labels.length;
        }
        let lowBits=target.graphMask;
        while(lowBits) {
          const remainder=lowBits & (lowBits-1n);
          const position=table[Number((lowBits-remainder)%211n)];
          required((remainder | (1n << BigInt(position)))===lowBits,"low-edge reconstruction");
          const [v,u]=coordinates[position];
          if (supplied.checkVertexLists) {
            const imageV = Number((packedNames >> (5n*BigInt(v))) & 31n);
            const imageU = Number((packedNames >> (5n*BigInt(u))) & 31n);
            required(imageV === labels[v] && imageU === labels[u] && ((host[imageV] >> imageU) & 1),
              "packed image lookup");
            vertexWork.label_lookups += 2;
            vertexWork.linked_list_visits += u+v+2;
          }
          required((host[labels[v]] >> labels[u]) & 1,"low-bit sparse image edge");
          maskWork.low_edges++;
          lowBits=remainder;
        }
        let bits=target.graphMask;
        while (bits) {
          const high=bits.toString(2).length-1;
          const [v,u]=coordinates[high];
          required((host[labels[v]] >> labels[u]) & 1, "sparse image edge");
          bits %= 1n << BigInt(high);
          maskWork.selected_image_edges++; maskWork.original_image_log_halvings+=high;
        }
        maskWork.embeddings++;
      }
    }
    if (limit === total) add("root_embedding");
    else add(identity ? "identity" : "embedding");
  }
  for(let i=0;i<total;i++) {
    const bank=Math.floor(i/32),text=banks[bank][i%32];
    let word=0n;
    for(const c of text) word=64n*word+BigInt(alpha.indexOf(c));
    let consumed=0;
    const take=k=>{const big=BigInt(k),v=word&((1n<<big)-1n);word>>=big;consumed+=k;return v;};
    const small=k=>Number(take(k));
    const unary=()=>{let n=0;while(n<64&&!small(1))n++;required(n<64,"unterminated field");return n;};
    const gamma=()=>{const n=unary();return (1n<<BigInt(n))+take(n)-1n;};
    const n=small(5),p=small(5),z=small(2),seen=Array.from({length:z},()=>small(5));
    required(nat(n,2,22)&&nat(p,0,n)&&z<(p<2?2:3),"invalid pivot");
    required(new Set(seen).size===z&&seen.every(s=>nat(s,0,n)&&s!==p),"excluded names");
    const width=n*(n-1)/2;
    let graph;
    if(small(1)===0) graph=take(width);
    else {
      const count=small(6),shift=small(2);
      let changed=0n,lower=0;
      for(let j=0;j<count;j++){const bit=lower+(1<<shift)*unary()+small(shift);required(bit<width,"graph delta position");changed|=1n<<BigInt(bit);lower=bit+1;}
      graph=(bases[bank]&((1n<<BigInt(width))-1n))^changed;
    }
    const residualStart=consumed;
    supplied.onRowInput?.(i,{n,pivot:p,seen,graph,residual:word});
    const old=Array(n).fill(0), edges=[];
    for(let v=0;v<n;v++) for(let u=0;u<v;u++) if(((graph>>BigInt(v*(v-1)/2+u))&1n)!==0n) {
      old[u]|=1<<v;old[v]|=1<<u;edges.push([u,v]);
    }
    const m = edges.length;
    effort.neighborhood_list_pair_comparisons += m*(2*n*n-2*m+1);
    effort.neighborhood_mask_bit_tests += n*(n-1);
    const listed = new Set(edges.map(([u,v]) => 32*u+v));
    const listedEdge = (u,v) => listed.has(32*u+v) || listed.has(32*v+u);
    for (let u=0;u<n;u++) for (let v=0;v<n;v++) {
      required(listedEdge(u,v) === Boolean((old[u]>>v)&1), "triangle mask and edge list disagree");
    }
    function recoverPath(host,start,finish,len,rank,extension=-1) {
      const used=[start];
      while(used.length<len-1) {
        const last=used.at(-1);
        effort.rank_steps++; effort.rank_range_candidates+=host.length; effort.rank_neighbor_candidates+=sequence(host[last],host.length).length;
        const opts=sequence(host[last],host.length).filter(x=>x!==finish&&!used.includes(x));
        const scanned=[];
        for(let v=0;v<host.length;v++) {
          const extra=(last===p && v===extension)||(v===p && last===extension);
          if(v!==finish && !used.includes(v) && (extra||listedEdge(last,v))) scanned.push(v);
        }
        required(scanned.length===opts.length && opts.every((v,k)=>v===scanned[k]),"neighbor rank order");
        required(opts.length>0,"empty path radix");
        const k=BigInt(opts.length);
        used.push(opts[Number(rank%k)]);rank/=k;
      }
      return [...used,finish];
    }
    let sharedLayers = null;
    function closeShared(pivot,last,length) {
      if(last>=n || n<length || !old[last])return null;
      effort.original_reachability_vertex_visits += (length-2)*n;
      if(sharedLayers===null) {
        const depth=n<16?6:14;
        sharedLayers=[1<<pivot];
        for(let k=1;k<=depth;k++){
          let next=0;
          for(let u=0;u<n;u++)if(u!==pivot && (old[u]&sharedLayers[k-1])) next|=1<<u;
          sharedLayers.push(next);
        }
        effort.shared_reachability_vertex_visits += depth*n;
      }
      const path=[last];
      function walk(u,left,seen){
        effort.reversed_path_nodes++;
        if(left===0)return Boolean((old[u]>>pivot)&1);
        for(let m=old[u]&sharedLayers[left]&~seen;m;m&=m-1){const bit=m&-m,v=31-Math.clz32(bit);
          if (supplied.checkMaskActions) {
            required(table[bit % 211] === v, "low path selection");
            maskWork.path_choices++;
            maskWork.path_log_halvings += v;
          }
          if(v===pivot)continue;path.push(v);if(walk(v,left-1,seen|bit))return true;path.pop();
        }
        return false;
      }
      if(!walk(last,length-2,1<<last))return null;
      return [pivot,...path.reverse()];
    }
    function closeThrough(start,finish,length){
      if(supplied.sharedLayers) return closeShared(start,finish,length);
      if (finish>=n || n<length || !old[finish]) return null;
      const layers=[1<<finish];
      for(let d=1;d<=length-2;d++) {
        let admitting=0;
        for(let v=0;v<n;v++)if(v!==finish&&(old[v]&layers[d-1]))admitting|=1<<v;
        layers.push(admitting);
      }
      const path=[start];
      function find(u,k,visited) {
        if(k===0)return Boolean((old[u]>>finish)&1);
        for(const v of sequence(old[u]&layers[k]&~visited,n)) {
          if(v===finish)continue;
          path.push(v);if(find(v,k-1,visited|(1<<v)))return true;path.pop();
        }
        return false;
      }
      if (!find(start,length-2,1<<start)) return null;
      return [...path,finish];
    }
    const index = supplied.countEdgeComparisons ? Array.from({length:n},()=>Array(n).fill(0)) : null;
    if (index) edges.forEach(([u,v],k)=>{index[v][u]=k+1;});
    const validWalk=(host,path)=>path.every(x=>nat(x,0,host.length))&&path.slice(1).every((v,k)=>{if(measure)measure(path[k],v);return (host[path[k]]>>v)&1;});
    const ambientCap=supplied.ambientCap??21;
    listVisits.sequential+=n+(n<ambientCap?1:0);
    for(let j=0;j<n+(n<ambientCap?1:0);j++) {
      supplied.onNeighborStart?.(i,j,consumed-residualStart);
      currentNeighbor=j;
      if(j===p||seen.includes(j))continue;
      if(index) measure=(u,v)=>{const len=edges.length+1,forward=index[u]?.[v]??0,reverse=index[v]?.[u]??0;let count;if(u===p&&v===j)count=1;else if(forward)count=1+forward;else if(v===p&&u===j)count=len+1;else if(reverse)count=len+1+reverse;else throw Error("absent measured edge");checkedPairs++;comparisons+=count;};
      if (supplied.checkMaskActions) {
        const hi = Math.max(p,j), lo = Math.min(p,j);
        hostMask = graph | (1n << BigInt(hi*(hi-1)/2+lo));
      }
      const host=old.slice();
      if(j===n) host.push(0);
      host[p]|=1<<j;host[j]|=1<<p;
      supplied.onExtension?.(i,host,j);
      const np=sequence(host[p],host.length),nj=sequence(host[j],host.length);
      let forced=false;
      for(const [center,neighbors] of [[p,np],[j,nj]]) if(center<2&&neighbors.length>=3) {
        required(neighbors.slice(0,3).every(v=>(host[center]>>v)&1),"mark crowd");
        if(measure)neighbors.slice(0,3).forEach(v=>measure(center,v));add("degree_overflow");forced=true;break;
      }
      if(forced)continue;
      for(const [center,neighbors] of [[p,np],[j,nj]]) if(neighbors.length>=4&&neighbors[0]<2) {
        required((host[neighbors[0]]>>center)&1,"cubic center");
        required(neighbors.slice(0,4).every((v,k,a)=>(k===0||a[k-1]<v)&&((host[center]>>v)&1)),"cubic overflow");
        if(measure){measure(neighbors[0],center);neighbors.slice(0,4).forEach(v=>measure(center,v));}add("full_neighbor");forced=true;break;
      }
      if(forced)continue;
      let ring=null;
      for(const a of sequence(old[p],n)) {
        if(a===j)continue;
        const b=sequence(old[j]||0,n).find(b=>b!==p&&((old[a]>>b)&1));
        if(b!==undefined){ring=[p,a,b,j];break;}
      }
      if(!ring && automatic) ring=closeThrough(p,j,8)||closeThrough(p,j,16);
      if(!ring) {
        if(!automatic && small(1)===0) ring=rankless?closeThrough(p,j,8):recoverPath(old,p,j,8,gamma());
        else {
          const kind=automatic ? (small(1)===0 ? 2 : (small(1)===0 ? 0 : 3)) : small(2);
          if(kind===1) ring=rankless?closeThrough(p,j,16):recoverPath(old,p,j,16,gamma());
          else if(kind===3) {
            const len=small(5),path=recoverPath(host,0,1,len,gamma(),j);
            required(path.length-1<d&&validWalk(host,path),"shorter route");
            supplied.onShorterPath?.(i,path.length);
            add("shorter_walk");continue;
          } else {
            const start=consumed-residualStart;
            const child=i-1-Number(gamma());
            supplied.onReferenceCode?.(i,j,child,start,consumed-residualStart);
            if(kind===2) {
              const labels=Array.from({length:host.length},(_,k)=>k);
              verifyCopy(host,labels,child,i,true);
            } else {
              const k=small(5),changed=take(k);
              const labels=Array.from({length:k},(_,v)=>(changed&(1n<<BigInt(v)))!==0n?small(5):v);
              verifyCopy(host,labels,child,i,false);
            }
            continue;
          }
        }
      }
      required(ring && [4,8,16].includes(ring.length)&&new Set(ring).size===ring.length,"simple dyadic cycle");
      if (supplied.checkVertexLists) {
        let seen = 0;
        for (const point of ring) {
          required(point >= 0 && point < host.length && !(seen & (1 << point)), "bounded fresh cycle");
          seen |= 1 << point;
        }
        vertexWork.rings++;
        vertexWork.ring_vertices += ring.length;
        vertexWork.pairwise_comparisons += ring.length * (ring.length-1) / 2;
      }
      required(ring[0]===p&&ring.at(-1)===j&&validWalk(host,[...ring,p]),"cycle edges");
      supplied.onRing?.(i,host,p,j,ring);
      add("cycle_"+ring.length);
    }
    required(word===0n,"trailing row data");
    supplied.onResidualEnd?.(i,consumed-residualStart);
    supplied.onState?.(i,n,graph);
    rows.push({order:n,edges,graphMask:supplied.checkMaskActions ? graph : null});
  }
  const path=[0,...Array.from({length:d-1},(_,i)=>i+2),1], start=Array(d+1).fill(0);
  const connect=(u,v)=>{start[u]|=1<<v;start[v]|=1<<u;};
  for(let i=0;i<d;i++)connect(path[i],path[i+1]);
  if(ear!==null) {
    required(nat(ear,0,1<<d)&&(ear&(2*ear))===0,"invalid matching");
    let label=d;
    for(let i=0;i<=d;i++){if(i===0||!(ear&(1<<(i-1)))){label++;start.push(0);}connect(path[i],label);}
  }
  measure=null;verifyCopy(start,rootNames,root,total,false);
  return {distance:d,ear_mask:ear,rows:total,root,listVisits,...(supplied.checkVertexLists?{vertexWork}:{}),...(supplied.checkMaskActions?{maskWork}:{}),...(supplied.countEdgeComparisons?{checkedPairs,comparisons}:{}),effort,branch_witnesses:Object.values(tally).reduce((a,b)=>a+b,0)-1,witnesses:tally};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , file] = process.argv;
  if (!file) throw Error("usage: node audit_saturated_source.mjs <candidate.lean[.gz]>");
  const artifact = readFileSync(file);
  const bytes = artifact[0] === 31 && artifact[1] === 139 ? gunzipSync(artifact) : artifact;
  const source = new TextDecoder("utf-8", {fatal: true}).decode(bytes);
  const verdict = auditLean(source);
  process.stdout.write(JSON.stringify({
    expanded_source_bytes: bytes.length,
    expanded_source_sha256: createHash("sha256").update(bytes).digest("hex"),
    ...verdict,
  }, null, 2) + "\n");
}
