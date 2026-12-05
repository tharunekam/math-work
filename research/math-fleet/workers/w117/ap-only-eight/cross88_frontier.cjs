#!/usr/bin/env node
// The watched-literal and roster implementations come from the W117 Frontier6 audit at e5803fed4b18739f775f895795de14e4712f3719.
'use strict';
const fs=require('node:fs'), crypto=require('node:crypto'), zlib=require('node:zlib');
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
function closures(original,additional,cubes) {
 const rows=[...original,...additional],OFFSET=278,ws=Array.from({length:557},()=>[]),idx=[],vals=new Int8Array(279),trail=[];let head=0;
 function value(l){return (l<0?-1:1)*vals[Math.abs(l)]}
 function put(l){const q=value(l);if(q)return q>0;trail.push(l);vals[Math.abs(l)]=l<0?-1:1;return true}
 function reset(m){while(trail.length>m)vals[Math.abs(trail.pop())]=0;head=m}
 for(let i=0;i<rows.length;i++){const r=rows[i];idx.push([0,1]);if(r.length===1){if(!put(r[0]))throw Error('base clash')}else{ws[OFFSET+r[0]].push(i);ws[OFFSET+r[1]].push(i)}}
 function bcp(){while(head<trail.length){const l=-trail[head++],watchers=ws[l+OFFSET];let j=0;
 while(j<watchers.length){const id=watchers[j],c=rows[id],w=idx[id],wi=c[w[0]]===l?0:1;
 if(c[w[wi]]!==l)throw Error('broken watch');const other=w[wi^1],o=c[other];if(value(o)>0){j++;continue}
 let move=-1;for(let t=0;t<c.length;t++){if(t!==other&&value(c[t])>=0){move=t;break}}
 if(move>=0){w[wi]=move;watchers[j]=watchers[watchers.length-1];watchers.pop();ws[OFFSET+c[move]].push(id)}
 else{if(!put(o))return id+1;j++}}}return 0}
if(bcp())throw Error('global root already conflicts');const start=trail.length,answer=[];for(const g of cubes){let ok=true;for(const v of g)if(!put(v))ok=false;const conflict=ok?bcp():-1;answer.push(conflict===0?trail.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)):null);reset(start)}return answer}
function getRoster(f){const groups=[['external28',f.initial_externally_exhausted],['external1098',f.complete_subcube_runs.map(x=>x.cube)],['pending53',f.pending]],root={};for(const [,gs] of groups)for(const g of gs){let at=root;for(const v of g){if(at.end||at.width&&at.width!==Math.abs(v))throw Error('prefix width');at.width=Math.abs(v);at=at[v]??={}}if(Object.keys(at).length)throw Error('double');at.end=true}const holes=[];function rec(t,p){if(t.end)return;for(const v of [t.width,-t.width]){if(t[v])rec(t[v],[...p,v]);else holes.push([...p,v])}}rec(root,[]);if(holes.length!==1012)throw Error('holes');groups.push(['omitted1012',holes]);const out=groups.flatMap(([kind,qs])=>qs.map((guard,i)=>({kind,index:i,guard})));if(out.length!==2191)throw Error('total');return out}

const [formulaFile, geometryFile, terminalFile, frontierFile] = process.argv.slice(2);
const [formula, geometry, terminal] = [formulaFile, geometryFile, terminalFile].map(file => fs.readFileSync(file));
const frontier = zlib.gunzipSync(fs.readFileSync(frontierFile));
const sourceDigest = [formula, geometry, terminal, frontier].map(sha);
const expected = ["0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729", "771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e", "3a9568b8cdb26c8fa7f388c45c500a4f2622dc4b110f85f4a35983ccd7db2a5d", "3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a"];
if (sourceDigest.some((hash, i) => hash !== expected[i])) throw Error("Incorrect source file");
const parse = bytes => bytes.toString("ascii").trimEnd().split("\n").slice(1).map(line => line.trim().split(/\s+/).map(Number).slice(0,-1));
const original = parse(formula), geo = parse(geometry), term = parse(terminal);
const roster = getRoster(JSON.parse(frontier)), assumptions = roster.map(row => row.guard);
const base = closures(original, [], assumptions);
const terminalOnly = closures(original, term, assumptions);
const geometryOnly = closures(original, geo, assumptions);
const combined = closures(original, [...term, ...geo], assumptions);
function compare(from, to) {
  const old_closed = {}, new_closed = [], extra_units = [];
  for (const [i, guard] of roster.entries()) {
    const old = from[i], current = to[i];
    if (!old) {
      if (current) throw Error("Previously conflicting cell reopened");
      old_closed[guard.kind] = (old_closed[guard.kind] || 0) + 1;
    } else if (!current) {
      new_closed.push(guard);
    } else {
      if (old.some(lit => !current.includes(lit))) throw Error("Lost a prior derived literal");
      const extras = current.filter(lit => !old.includes(lit));
      if (extras.length) extra_units.push([guard.kind, guard.index, extras]);
    }
  }
  return {old_closed, new_closed, extra_units};
}
console.log(JSON.stringify({guards:roster.length, baseline_to_terminals:compare(base, terminalOnly), baseline_to_AP:compare(base, geometryOnly), baseline_to_both:compare(base, combined), AP_only_to_both:compare(geometryOnly, combined)}, null, 2));
