#!/usr/bin/env node

/* Rebuild every native host and replay each underlying geometric certificate. */

import {readFileSync, writeFileSync} from 'node:fs';

function buildHosts(sample) {
  const powers = [1, 3, 9, 27, 81, 243, 729];
  const label = coords => coords.reduce((n, x) => 3*n + x, 0);
  function sums(size) {
    const rows = Array.from({length:size}, () => new Uint16Array(size));
    for (let x = 0; x < size; x++) for (let y = 0; y < size; y++) {
      let total = 0;
      for (const p of powers) {
        if (p >= size) break;
        total += ((Math.floor(x/p) + Math.floor(y/p)) % 3) * p;
      }
      rows[x][y] = total;
    }
    return rows;
  }
  const low = sums(81), high = sums(27);
  const add = (x,y) => low[x%81][y%81]+81*high[Math.floor(x/81)][Math.floor(y/81)];
  const neg = Array.from({length:2187}, (_, x) => add(x,x));
  const sub = (x,y) => add(x, neg[y]);
  const rep = x => Math.min(x,neg[x]);
  const line = (p,q) => [rep(p),rep(q),rep(add(p,q)),rep(sub(p,q))];
  const projective = [];
  for(let x=1; x<2187; x++) if(x<neg[x]) projective.push(x);
  const sorted = set => [...set].sort((x,y)=>x-y);
  const baseOccupied = new Set();
  const known = new Map([[1,0],[2,0]]);
  const supports = sample.specification.map(([a,b,c]) => {
    const pts = [[a,0],[b,0],[c,1]].map(([r,s]) => label([...sample.rows[r],(sample.phases[r]+s)%3]));
    const total = add(pts[0],add(pts[1],pts[2])), hole=rep(total);
    const support = new Set([hole]);
    for(let i=0;i<3;i++) for(let j=0;j<i;j++){
      const d=rep(sub(pts[i],pts[j]));
      support.add(d);
      for(const orient of [d,neg[d]]){
        if(known.has(orient)&&known.get(orient)!==total) throw Error("Conflicting prescribed orbit");
        known.set(orient,total);
      }
    }
    if(support.size!==4 || [...support].some(d=>baseOccupied.has(d))) throw Error("Invalid native support");
    for(const d of support)baseOccupied.add(d);
    return {hole,points:sorted(support)};
  });
  const lifted=sample.rows.flatMap(vec=>[0,1,2].map(t=>label([...vec,t])));
  const usedDifferences=new Set();
  for(const x of lifted)for(const y of lifted)if(x!==y)usedDifferences.add(rep(sub(x,y)));
  const domains = supports.map(({hole,points})=>{
    const G=new Set(points), seen=new Set(), hosts=[];
    for(const q of projective){
      if(G.has(q))continue;
      const H=new Set([q,...points]);
      for(const p of points){H.add(rep(add(q,p)));H.add(rep(sub(q,p)));}
      if(H.size!==13)throw Error("Invalid projective plane");
      const plane=sorted(H), key=plane.join(',');
      if(seen.has(key))continue;
      seen.add(key);
      if(plane.some(d=>!G.has(d)&&(baseOccupied.has(d)||usedDifferences.has(d))))continue;
      for(const a of plane.filter(d=>!G.has(d))){
        for(const v of points.filter(d=>d!==hole)){
          const nonshort=new Set([...points,...line(a,hole),...line(a,v)]);
          const native=plane.filter(d=>!nonshort.has(d));
          if(native.length!==4)throw Error("Expected four short directions");
          if(nonshort.has(1)&&!G.has(1))continue;
          let compatible=true;
          for(let i=0;i<4;i++)for(let j=0;j<i;j++){
            if(rep(add(native[i],native[j]))===1||rep(sub(native[i],native[j]))===1)compatible=false;
          }
          if(compatible)hosts.push([v,a,...native]);
        }
      }
    }
    hosts.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
    if(new Set(hosts.map(x=>x[0]+','+x[1])).size!==hosts.length)throw Error("Nonunique (v,a)");
    return hosts;
  });
  if(domains.reduce((s,d)=>s+4*d.length,0)!==167076||known.size!==218)throw Error("Sample domain mismatch");
  return {domains,long_holes:supports.map(s=>s.hole).sort((a,b)=>a-b),signed_base:[...known].sort((x,y)=>x[0]-y[0])};
}

function replayScreenInputs(geometry, direct, bank) {
  function need(q, why) { if(!q) throw Error(why); }
  const add = (x,y) => { let t=0; for(let p=1;p<2187;p*=3) t+=p*((Math.floor(x/p)+Math.floor(y/p))%3); return t; };
  const neg=x=>add(x,x), sub=(x,y)=>add(x,neg(y));
  const base=new Map(geometry.signed_base);
  function nonlinear(seed,D) {
    need(seed.length===3 && new Set(seed).size===3 && seed.every(v=>Number.isInteger(v)&&v>=0&&v<2187),"Invalid triangle");
    const t=add(seed[0],add(seed[1],seed[2]));
    for(let i=0;i<3;i++)for(let j=0;j<i;j++){const d=sub(seed[i],seed[j]); if(D.has(d)&&D.get(d)!==t) return true;}
    return false;
  }
  function extras(short) {
    const D=new Map(base);
    for(const d of short){need(d<neg(d)&&!D.has(d)&&!D.has(neg(d)),"Illegal short hypothesis");D.set(d,0); D.set(neg(d),0);}
    return D;
  }
  function hull(seed,D) {
    const list=[...new Set(seed)], covered=new Set(list);
    for(let i=0;i<list.length&&list.length<28;i++)for(let j=0;j<i&&list.length<28;j++){
      const d=sub(list[i],list[j]); if(!D.has(d)) continue;
      const z=sub(D.get(d),add(list[i],list[j])); if(!covered.has(z)){covered.add(z);list.push(z);}
    }
    return covered;
  }
  const sorted=s=>[...s].sort((a,b)=>a-b);
  const same=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
  function verifySparse(short){
    const facts=short.map(d=>[d,0]);
    const clause=bank.forbidden_conjunctions.find(x=>JSON.stringify(x.required_extra_projective_defects)===JSON.stringify(facts));
    need(clause,"Missing historic sparse proof");
    const proof=bank.proof_bank[clause.proof_sha256[0]].certificate,D=extras(short);
    for(const round of proof.rounds){
      const proposed=new Map();
      for(const w of round) {
        need(nonlinear(w.first,D)&&nonlinear(w.second,D),"Missing noncollinear seed");
        const A=hull(w.first,D),B=hull(w.second,D);
        need(w.shared.length===3&&new Set(w.shared).size===3&&w.shared.every(p=>A.has(p)&&B.has(p)),"Missing intersection");
        let joint=hull(sorted(new Set([...A,...B])),D);
        for(const g of w.glue||[]){
          need(nonlinear(g.seed,D)&&(g.shared.length===4&&new Set(g.shared).size===4||nonlinear(g.shared,D)),"Invalid gluing");
          const extra=hull(g.seed,D);need(g.shared.every(p=>joint.has(p)&&extra.has(p)),"Disjoint gluing");
          joint=hull(sorted(new Set([...joint,...extra])),D);
        }
        need(joint.size>=28,"Joint plane did not exceed its bound");
        const [x,y,z]=w.shared,t=add(x,add(y,z));
        for(const a of w.shared)for(const b of w.shared)if(a!==b) {
          const d=sub(a,b);need((!proposed.has(d)||proposed.get(d)===t)&&(!D.has(d)||D.get(d)===t),"Wrong inferred line");
          proposed.set(d,t);
        }
      }
      need([...proposed.keys()].some(k=>!D.has(k)),"Round adds no information");
      for(const [d,t]of proposed)D.set(d,t);
    }
    need(proof.terminal.type==="direct-oversize"&&nonlinear(proof.terminal.first,D)&&hull(proof.terminal.first,D).size>=28,"Terminal proof failed");
    return clause.proof_sha256[0];
  }
  const oversize=[],closed=[]; let joins=0,closedPairs=0;
  need(direct.sample===323 && direct.bare_signed_directions===base.size,"Wrong bare source");
  for(const row of direct.physical_certificates) {
    const d=row.direction, c=row.certificate, D=extras([d]);
    need(neg(d)===row.opposite&&nonlinear(c.seed,D),"Bad direct certificate seed");
    const points=new Set(c.seed);
    for(const [x,y,z]of c.joins){
      const r=sub(x,y);need(x!==y&&points.has(x)&&points.has(y)&&!points.has(z)&&D.has(r)&&z===sub(D.get(r),add(x,y)),"Invalid recorded forced join");
      points.add(z);joins++;
    }
    need(points.size===row.hull_size,"Inconsistent hull size");
    if(row.code===1){need(points.size===28,"Not oversized");oversize.push(d);}
    else {
      need(row.code===2&&points.size>3&&points.size<27&&same(points,c.closed_points),"Wrong small hull");
      const X=[...points];
      for(let i=0;i<X.length;i++)for(let j=0;j<i;j++){
        const r=sub(X[i],X[j]);need(D.has(r)&&points.has(sub(D.get(r),add(X[i],X[j]))),"Open small hull");closedPairs++;
      }
      closed.push(d);
    }
  }
  const failed=new Set([...oversize,...closed]), candidates=new Set([...failed,...direct.surviving_direct_directions]);
  need(failed.size===oversize.length+closed.length&&same(failed,direct.excluded_short_directions),"Duplicate or missing direct certificate");
  need(!candidates.has(1446)&&candidates.size===983&&candidates.size===failed.size+direct.surviving_direct_directions.length,"Direct domain mismatch");
  for(let d=1;d<2187;d++)if(d<neg(d))need(candidates.has(d)===(!base.has(d)&&d!==1446),"Wrong direct domain");
  need(same(geometry.long_holes,direct.structural_holes.map(h=>h.projective_direction))&&geometry.long_holes.every(d=>failed.has(d)),"Unverified long hole");
  return {oversized:sorted(oversize),closed_small:sorted(closed),conditional1446:verifySparse([1446]),prior_pair_rule:verifySparse([855,959]),terminal_join_steps:joins,closed_point_pairs:closedPairs};
}

function applyHostExclusions(geometry, proof, prior) {
  const O=new Set(proof.oversized), C=new Set(proof.closed_small), holes=new Set(geometry.long_holes);
  const keys=["direct_oversized","direct_closed_small","direct_union","historic_single_1446","all_111_single_directions","historic_448","new_over_historic_448","excluded_all","survives_all"];
  const sums=Object.fromEntries(keys.map(k=>[k,0])), orbits=[];
  const previously=prior.checked.map(([o,c])=>o+":"+c).sort(), found=[];
  const hex=bytes=>[...bytes].map(b=>b.toString(16).padStart(2,"0")).join("");
  for(const [orbit,opts] of geometry.domains.entries()){
    const masks=Object.fromEntries(keys.map(key=>[key,new Uint8Array(Math.ceil(opts.length/8))]));
    const counts=Object.fromEntries(keys.map(key=>[key,0]));
    for(let j=0;j<opts.length;j++){
      const shorts=opts[j].slice(2);
      if(shorts.length!==4||new Set(shorts).size!==4||shorts.some(d=>holes.has(d)))throw Error("Bad short support");
      const os=shorts.some(d=>O.has(d)),cs=shorts.some(d=>C.has(d)),u=shorts.includes(1446);
      const history=u||(shorts.includes(855)&&shorts.includes(959)),direct=os||cs, unary=direct||u, all=unary||history;
      if(history)for(let k=0;k<4;k++)found.push(orbit+":"+(4*j+k+1));
      const vals=[os,cs,direct,u,unary,history,all&&!history,all,!all];
      for(let k=0;k<keys.length;k++)if(vals[k]){const key=keys[k];masks[key][j>>3]|=1<<(j%8);counts[key]+=4;sums[key]+=4;}
    }
    if(counts.excluded_all+counts.survives_all!==4*opts.length)throw Error("Incomplete classification");
    orbits.push({orbit,unsigned_geometries:opts.length,signed_placements:4*opts.length,signed_counts:counts,mask_hex:Object.fromEntries(keys.map(k=>[k,hex(masks[k])]))});
  }
  if(JSON.stringify(found.sort())!==JSON.stringify(previously)||found.length!==448)throw Error("Previous 448 actual IDs differ");
  return {sample:323,canonical_input_commit:"b64214ec2bc8459016e98b38bdd3a4be5cb333ce",direct_physical_input_commit:"190d146d855dcfecfcea94ead9f7d288c0231e00",sparse_physical_input_commit:"a59a3288ec8931a93ea0fbeabf2e2d16be932da9",previous_single_audit_commit:"6faf5f568256965e63e2f5c60396ce6e4bb0f8ab",signed_host_total:orbits.reduce((n,o)=>n+o.signed_placements,0),direct_directions:{oversized:proof.oversized,closed_small:proof.closed_small},conditional_single_forbidden_direction:1446,prior_joint_short_facts:[855,959],local_proof_replays:{direct_mandatory_joins:proof.terminal_join_steps,direct_closed_pairs:proof.closed_point_pairs,conditional_single_certificate:proof.conditional1446,prior_two_fact_certificate:proof.prior_pair_rule},signed_counts:sums,wholly_exhausted_orbits:orbits.filter(o=>o.signed_counts.survives_all===0).map(o=>o.orbit),mask_encoding:"Hex bytes. LSB-first bit j in orbit i selects the unsigned host numbered j from zero in sorted (PG(v), PG(a)) order. Its four one-based signed case IDs are 4j+1 through 4j+4, in (s_a,s_v) lexicographic order. Null trailing bits are unused.",orbits,ambient_completion_proved:false};
}

const usage = "node verify-short-hosts.mjs RIGID-BOSE-SCREEN.json DIRECT-CENSUS.json SPARSE-BANK.json PRIOR-SINGLE-AUDIT.json OUTPUT.json";
if (process.argv.length !== 7) throw Error(usage);
const [catalogueFile, directFile, sparseFile, priorFile, outputFile] = process.argv.slice(2);
const readJSON = p => JSON.parse(readFileSync(p, "utf8"));
const geometry = buildHosts(readJSON(catalogueFile).survivors[323]);
const proof = replayScreenInputs(geometry, readJSON(directFile), readJSON(sparseFile));
const result = applyHostExclusions(geometry, proof, readJSON(priorFile));
writeFileSync(outputFile, JSON.stringify(result) + "\n");
console.log(JSON.stringify(result.signed_counts));
