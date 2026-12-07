import fs from 'node:fs';
import { active,G,Q,original,marks,requireThat,req,root,codec,sha,mark,banned,certifyFamily } from './verify-native-mark-projection.mjs';
const need=requireThat;
function stream(b) {
  let i=0;
  function next(){
    let x=0;
    for(let j=0;j<6;j++){
      need(i<b.length,'truncated');
      let k=b[i++];
      x+=(k&127)*128**j;
      if(k<128)return x;
    }
    throw Error('varint');
  }
  return {
    next,has:()=>i<b.length
  };
}
function proofClauses(p){
  const b=codec.decode(p.packed_base64);
  need(codec.sha256(b)===p.packed_sha256,'triangle roster hash');
  const r=stream(b),seq=()=>Array.from({
    length:r.next()
  },()=>r.next());
  const rows=[];
  for(let n=r.next();n-->0;){
    rows.push(seq());
    r.next();
    for(let j=2*r.next();j-->0;)r.next();
    r.next();
    r.next();
    seq();
    seq();
    for(let j=5*r.next();j-->0;)r.next();
  }
  need(rows.length===2784&&!r.has(),'triangle roster length');
  return rows;
}
function historicalClauses(p){
  const r=stream(codec.decode(p.packed_base64)),dict=[],rows=[];
  for(let v=0,n=r.next();n-->0;){
    v+=r.next();
    dict.push(v);
  }
  let prev=[];
  for(let n=p.clauses;n-->0;){
    const h=r.next(),z=r.next(),row=prev.slice(0,h);
    need(h<=prev.length&&z>0,'clause prefix');
    for(let i=0,v=row.at(-1)??0;i<z;i++){
      v+=r.next();
      row.push(v);
    }
    rows.push(row.map(k=>dict[k]));
    prev=row;
  }
  need(!r.has()&&rows.length===73237,'historical extent');
  return rows;
}

const result=req('native-clause-projection-25.json');
requireThat(sha(Q)===result.previous_sha256,'wrong previous signed mask');
const historical=historicalClauses(root('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/canonical-73237.json'));
const triangles=proofClauses(req('bare-2784-signed-clauses.json'));
const succ = new Map();
for(let s=0;s<36;s++)for(const r of active[s]){
 const cells=[...new Set(r.tab.map(p=>G.code(...p)))];
 for(const c of cells){if(c%G.N===0)continue;const d=Math.floor(c/G.N),t=c%G.N,A=[...G.arms(d,t),G.rep[t]];
  if(!marks[s].some(y=>A.includes(y)))continue;
  if(!succ.has(c))succ.set(c,{s,rows:0,cells:new Set(cells)});
  const h=succ.get(c);requireThat(h.s===s,'same root crosses multiple native marks');h.rows++;
  for(const v of h.cells)if(!cells.includes(v))h.cells.delete(v);
 }
}
const arrows=[];let unique=0,activeAntecedents=0;
for(const [c,r]of [...succ].sort((a,b)=>a[0]-b[0])){
 const v=[...r.cells].filter(x=>x!==c).sort((a,b)=>a-b);
 if(v.length)activeAntecedents++;if(r.rows===1)unique++;for(const u of v)arrows.push([c,u]);
}
requireThat(succ.size===15603&&activeAntecedents===15568&&unique===5397&&arrows.length===61813,'positive implication counts');
const encoded=Buffer.alloc(8*arrows.length);for(const [i,[a,b]]of arrows.entries()){encoded.writeUInt32LE(a,8*i);encoded.writeUInt32LE(b,8*i+4);}
requireThat(sha(encoded)===result.ordered_horn_sha256,'complete positive implication digest');
if(process.argv[2])fs.writeFileSync(process.argv[2],encoded,{flag:'wx'});
const originalRows=active.flat().length;
for(const rec of result.retired){
 const [s,id]=rec.key.split(':').map(Number),row=active[s].find(r=>r.id===id);requireThat(row,'missing signed row');
 const all=rec.source===0?historical:rec.source===2?triangles:null;
 requireThat(all&&JSON.stringify(all[rec.ordinal])===JSON.stringify(rec.literals),'frozen physical clause');
 const facts=new Set([...original,...row.tab.map(p=>G.code(...p))]);
 requireThat(rec.literals.every(c=>facts.has(c)),'each cited physical antecedent must occur');
 active[s]=active[s].filter(r=>r.id!==id);
}
requireThat(originalRows-active.flat().length===48&&active.flat().length===20217,'changed native rows');
let comparisons=0;for(const [c,s,h]of result.lost_families)comparisons+=certifyFamily(c,s,h);
for(const[c]of result.lost_families)mark(Math.floor(c/G.N),c%G.N);
requireThat(sha(Q)===result.result_sha256,'expanded unary bitmap');
console.log(JSON.stringify({physical_clauses:result.retired.length,remaining_native:active.flat().length,
  carrier_comparisons:comparisons,forbidden_families:result.lost_families.length,conditional_horn_edges:arrows.length,
  result_sha256:sha(Q)}));
