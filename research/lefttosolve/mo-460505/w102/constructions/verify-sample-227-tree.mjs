import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { pathToFileURL } from 'node:url';

const sources = {
  "rigid-bose-screen.json": "5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce",
  "k10-factorizations.txt": "f9b1dadfe373c8fd647d8b585bf8b5641dfd642f",
  "sample-227-two-hosts.json": "0285ec4297d22e2467a57b3b193721499359d38e",
  "sample-227-orbit-11-complete.json": "92574a0fe38764ce6925134fd43cc6eed363409b",
  "sample-227-orbit-5-complete.json": "1dbcb3e65540f30d0d1f618a78b0c1b448bb81cc",
  "sample-227-orbit-11-complete-child-02.json": "166eb3d6aefb78fc4751e905f555ff38ce656ceb",
  "sample-227-orbit-11-complete-child-03.json": "2e27669e7e33133b6d2045d9dd1441b294c73b5b",
  "sample-227-third-choice-4-complete.json": "bbee1fb4bcbd0567a57d8f24a3d0386f4dcbaa74",
  "sample-227-third-choice-5-complete.json": "cd21e36fe44a48e837d88fd9e8867da18e5a1914",
  "sample-227-depth-5.json": "b683fd1f2dd4d904028146eed5ddc951d1a4ab87",
  "sample-227-choice-2-exclusion.json": "36375b5d177fab57b502d03d05915828644aaabe",
  "sample-227-choice-3-exclusion.json": "e0692f8a2e096ac8761a27aabdb5c2968609e0e1"
};

// Verify the fixed two-host subtree using arithmetic in F_3^7 and the catalogue.
// Input files must come from the constructions directory of the recorded source revision.
export function verifySample227Tree(files, inspectSecondary) {
  const get = name => JSON.parse(files[name]);
  const require = (value, message) => { if (!value) throw new Error(message); };
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const catalogue = get('rigid-bose-screen.json').survivors[227];
  const factors = files['k10-factorizations.txt'].trim().split(/\r?\n/)[catalogue.factorization].trim().split(/\s+/);
  const inf = catalogue.infinity;
  const labels = Array.from({length:10}, (_,i)=>i).filter(i=>i!==inf);
  const triples = [];
  for (const factor of factors) {
    const edges = factor.match(/../g).map(pair=>[Number(pair[0]), Number(pair[1])]);
    const atInfinity = edges.filter(pair=>pair.includes(inf));
    require(atInfinity.length===1, 'Missing or repeated edge at infinity');
    const opposite = atInfinity[0].find(x=>x!==inf);
    for (const [a,b] of edges) if (a!==inf && b!==inf) {
      triples.push([labels.indexOf(a), labels.indexOf(b), labels.indexOf(opposite)]);
    }
  }
  require(same(triples,catalogue.specification), 'The catalogue and one-factorization disagree');
  const n = 2187;
  const encode = digits => digits.reduce((a,b)=>3*a+b,0);
  const makeBlock = size => Array.from({length:size},(_,a)=>
    Uint8Array.from({length:size},(_,b)=>{
      let value=0;
      for (let pow=1; pow<size; pow*=3) value+=pow*((Math.floor(a/pow)+Math.floor(b/pow))%3);
      return value;
    }));
  const low=makeBlock(27), high=makeBlock(81);
  const add=(a,b)=>27*high[Math.floor(a/27)][Math.floor(b/27)]+low[a%27][b%27];
  const neg=Uint16Array.from({length:n},(_,i)=>add(i,i));
  const sub=(a,b)=>add(a,neg[b]);
  const pclass=a=>Math.min(a,neg[a]);
  const pg=Array.from({length:n-1},(_,i)=>i+1).filter(x=>x<neg[x]);
  const index = new Map(pg.map((x,i)=>[x,i]));
  const line=(a,b)=>[a,b,pclass(add(a,b)),pclass(sub(a,b))];
  const space=(G,a)=>new Set([a,...G,...G.flatMap(g=>line(g,a))]);
  const shape=(G,h,v,a,H)=>{
    const ax=line(h,a).filter(x=>x!==a), vx=line(v,a).filter(x=>x!==v);
    const notShort=new Set([...G,...ax,...vx]);
    const shorts=[...H].filter(x=>!notShort.has(x));
    require(H.size===13 && shorts.length===4,'Malformed local three-space');
    return {ax,vx,shorts};
  };
  const setDefect=(t,d,v)=>{
    for (const e of [d,neg[d]]) {
      require(t[e]===-1 || t[e]===v,'Contradictory prescribed join');
      t[e]=v;
    }
  };
  const applyHost=(t,placement,a,v,sa,sv)=>{
    for (const d of placement.ax) setDefect(t,d,sa?neg[a]:a);
    for (const d of placement.vx) setDefect(t,d,sv?neg[v]:v);
    for (const d of placement.shorts) setDefect(t,d,0);
  };
  const seedTable = new Int16Array(n).fill(-1);
  setDefect(seedTable,1,0);
  const Gs=[],holes=[];
  const point=(i,offset)=>encode([...catalogue.rows[i],(catalogue.phases[i]+offset)%3]);
  for (const [i,j,k] of triples) {
    const x=point(i,0),y=point(j,0),z=point(k,1), defect=add(add(x,y),z);
    const dirs=[pclass(sub(x,y)),pclass(sub(x,z)),pclass(sub(y,z))];
    for (const d of dirs) setDefect(seedTable,d,defect);
    Gs.push([...dirs,pclass(defect)]); holes.push(pclass(defect));
  }
  require(new Set(Gs.flat()).size===144,'Repeated projective support in seeds');
  const nodes=[
    ['sample-227-orbit-11-complete.json',-1,0], ['sample-227-orbit-5-complete.json',0,0],
    ['sample-227-orbit-11-complete-child-02.json',0,1], ['sample-227-orbit-11-complete-child-03.json',0,2],
    ['sample-227-third-choice-4-complete.json',0,3], ['sample-227-third-choice-5-complete.json',0,4],
    ['sample-227-depth-5.json',1,0], ['sample-227-choice-2-exclusion.json',1,1],
    ['sample-227-choice-3-exclusion.json',1,2]
  ];
  const certificates=nodes.map(([name])=>get(name));
  const linkedChildren=new Set();
  const counts=[];
  // All 121 projective planes containing the selected projective line are visited once.
  for (const [i,[name,parent,child]] of nodes.entries()) {
    const cert=certificates[i];
    const hosts=parent<0 ? get('sample-227-two-hosts.json').hosts :
      [...certificates[parent].input_hosts,certificates[parent].survivors[child].host];
    require(same(hosts,cert.input_hosts) && cert.sample_index===227 && cert.enumeration_exhausted,'Unexpected tree edge or incomplete node');
    if (parent>=0) linkedChildren.add(parent+','+child);
    const base=seedTable.slice(), fixedNonShort=new Set(Gs.flat()), fixedShort=new Set([1]);
    for (const rec of hosts) {
      const G=Gs[rec.orbit], a=encode(rec.vertex_a), v=encode(rec.vertex_v), H=space(G,a);
      const placement=shape(G,holes[rec.orbit],v,a,H);
      applyHost(base,placement,a,v,...rec.signs);
      for (const d of H) if (!placement.shorts.includes(d)) fixedNonShort.add(d);
      for (const d of placement.shorts) fixedShort.add(d);
    }
    const secants=new Set(), native=[...fixedShort];
    for (let j=0;j<native.length;j++) for (let k=0;k<j;k++) {
      for (const d of line(native[j],native[k]).slice(2)) secants.add(d);
    }
    require(!native.some(d=>secants.has(d)),'A fixed native point belongs to a native secant');
    const orbit=cert.selected_orbit_zero_based, G=Gs[orbit], h=holes[orbit], covered=new Set(G);
    const possible=new Map();
    let blocks=0;
    for (const p of pg) {
      if (covered.has(p)) continue;
      const H=space(G,p);
      for (const d of H) covered.add(d);
      blocks++;
      if (H.has(1) || [...H].some(d=>!G.includes(d) && fixedNonShort.has(d))) continue;
      for (const a of H) if (!G.includes(a)) for (const v of G) if (v!==h) {
        const placement=shape(G,h,v,a,H), S=placement.shorts;
        if ([...H].some(d=>!S.includes(d) && fixedShort.has(d)) || S.some(d=>secants.has(d))) continue;
        let rejected=false;
        for(let j=0;j<S.length;j++) for(let k=0;k<j;k++) {
          if(line(S[j],S[k]).slice(2).some(d=>fixedShort.has(d))) rejected=true;
        }
        if (!rejected) possible.set(index.get(v)+','+index.get(a),placement);
      }
    }
    require(blocks===121 && covered.size===1093 && possible.size*4===cert.signed_placements,'Wrong selected-orbit domain');
    const visited=new Set(), survivors=[];
    let direct=0,other=0;
    const mark=new Uint32Array(n);
    let stamp=0;
    for(const [vi,ai,sa,sv,stage,status,w] of cert.witnesses) {
      require((sa===0 || sa===1) && (sv===0 || sv===1),'Invalid signs');
      const key=[vi,ai,sa,sv].join(','), placement=possible.get(vi+','+ai);
      require(placement && !visited.has(key),'Missing or repeated signed placement');
      visited.add(key);
      if(stage==='survived' && status===0){survivors.push(key); continue;}
      require(status!==0,'Unrecognized positive row');
      if(stage!=='mandatory triangle' || status!==1){
        other++;
        if (inspectSecondary) {
          const table=base.slice();
          applyHost(table,placement,pg[ai],pg[vi],sa,sv);
          inspectSecondary({file:name,key,stage,status,w,table});
        }
        continue;
      }
      const table=base.slice();
      applyHost(table,placement,pg[ai],pg[vi],sa,sv);
      const pts=[0,w[0],w[1]];
      require(w[2]===28 && pts.every(x=>Number.isInteger(x) && x>=0 && x<n) && new Set(pts).size===3,'Invalid triangle seed');
      stamp++;
      for(const x of pts) mark[x]=stamp;
      for(let j=0;j<pts.length && pts.length<28;j++) for(let k=0;k<j && pts.length<28;k++) {
        const x=pts[j],y=pts[k],d=table[sub(x,y)]; if(d<0) continue;
        const z=sub(d,add(x,y));
        if(mark[z]!==stamp) {mark[z]=stamp;pts.push(z);}
      }
      require(pts.length===28,'Triangle failed to force its 28th distinct point');
      direct++;
    }
    const positive=cert.survivors.map(({host})=>{
      require(host.orbit===orbit,'Incorrect surviving orbit');
      return [index.get(encode(host.vertex_v)),index.get(encode(host.vertex_a)),...host.signs].join(',');
    });
    require(same(survivors,positive) && visited.size===possible.size*4 && visited.size===cert.signed_placements_checked,'Incomplete node coverage');
    counts.push({certificate:name,orbit,signed_placements:visited.size,direct_triangle_contradictions:direct,other_recorded_rejections:other,children:survivors.length});
  }
  require(certificates.every((c,i)=>c.survivors.every((_,j)=>linkedChildren.has(i+','+j))),'Unvisited surviving child');
  const sum=key=>counts.reduce((a,r)=>a+r[key],0);
  return {nodes:counts,signed_placements:sum('signed_placements'),direct_28_point_contradictions:sum('direct_triangle_contradictions'),other_recorded_rejections:sum('other_recorded_rejections'),linked_children:sum('children')};
}

export function loadInputs() {
  const files = {};
  for (const [name, pinned] of Object.entries(sources)) {
    const bytes = readFileSync(new URL(name, import.meta.url));
    const blob = createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex');
    if (blob !== pinned) throw new Error('File differs from the pinned Git object: ' + name);
    files[name] = bytes.toString('utf8');
  }
  return files;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifySample227Tree(loadInputs()), null, 2));
}
