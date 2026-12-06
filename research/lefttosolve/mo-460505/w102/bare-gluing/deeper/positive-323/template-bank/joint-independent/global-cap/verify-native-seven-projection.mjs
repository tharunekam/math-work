function projectNativeCorpus(g,domains,domainBytes,oldBits,oldPositive,initialNegatives,priorEdges,implications,nogoods){
 const N=2187,read=(a,k)=>Boolean((a[k>>3]>>(k&7))&1),write=(a,k)=>a[k>>3]|=1<<(k&7);
 const arms=(d,t)=>Array.from(new Set([d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]])).sort((a,b)=>a-b);
 const canon=(d,t)=>arms(d,t)[0]*N+t; const literal=(d,t)=>d*N+t;
 const signedOriginal=new Map([[1,0]]),nativeDirections=new Set;
 for(const {axes,hole,t}of g.initial){for(const d of axes)signedOriginal.set(d,t);for(const x of [...axes,hole])nativeDirections.add(x);}
 const bits=new Uint8Array(oldBits),direct=initialNegatives.map(([d,t])=>canon(d,t)),freshOrbits=[],decisive=[];
 for(const code of direct){const d=Math.floor(code/N),t=code%N;for(const a of arms(d,t))write(bits,literal(a,t));}
 const E=new Map;
 for(const [k,v]of [...priorEdges,...implications]) {if(!E.has(k))E.set(k,new Set);for(const y of v)E.get(k).add(y);}
 const originalKeys=new Set([...signedOriginal].map(([d,t])=>canon(d,t)));
 let rows=domains.flat(),pos=oldPositive;const stages=[];
 function reason(given){
  const table=new Map(signedOriginal),known=new Set(originalKeys),queue=[...originalKeys];
  function assign(key){if(known.has(key))return null;const d=Math.floor(key/N),t=key%N;
   for(const a of arms(d,t)){if(read(bits,a*N+t))return ['negative',key,a];if(table.has(a)&&table.get(a)!==t)return ['sum-conflict',key,a,table.get(a)];}for(const a of arms(d,t))table.set(a,t);
   known.add(key);queue.push(key);return null;}
  for(const [d,t]of given){const why=assign(canon(d,t));if(why)return why;}
  for(let i=0;i<queue.length;i++)for(const v of E.get(queue[i])||[]){const why=assign(v);if(why)return [queue[i],...why];}
  for(const clause of nogoods)if(clause.every(k=>known.has(k)))return ['forbidden-joint',...clause];
  return null;
 }
 for(let round=0;round<16;round++){
  const kept=[],removed=[],next=new Uint8Array(oldBits.length);for(const h of rows){
   const why=reason(h.cells);if(why){removed.push([h.support,h.id,why]);continue;}
   kept.push(h);for(const [d,t]of h.cells)write(next,d*N+t);
  }
  const miss=new Set;
  for(let i=0;i<pos.length;i++){let drop=pos[i]&~next[i];while(drop){const b=drop&-drop,k=i*8+Math.log2(b);drop-=b;const d=Math.floor(k/N),t=k%N;if(!t||read(bits,k))continue;miss.add(canon(d,t));}}
  const lost=[];for(const k of miss){const d=Math.floor(k/N),t=k%N,axes=arms(d,t),support=[...axes,g.rep[t]].filter(v=>nativeDirections.has(v));if(!support.length)continue;
   if(axes.some(v=>read(next,v*N+t)))throw Error('partial orbit');
   if(axes.some(v=>read(bits,v*N+t)))throw Error('baseline split');
   for(const v of axes)write(bits,v*N+t);
   lost.push({d,t,arms:axes,intersection:support});
  }
  stages.push({round,entering:rows.length,removed,genuinely_new_native_only_unsupported:lost,remaining:kept.length});
  rows=kept;pos=next;freshOrbits.push(...lost);
  if(!removed.length&&!lost.length)break;if(round===15)throw Error('native projection did not converge');
 }
 const outDomains=domains.map((v,s)=>{const ids=rows.filter(h=>h.support===s).map(h=>h.id);const mask=new Uint8Array(Uint8Array.fromBase64(domainBytes[s][2]).length);for(const id of ids)write(mask,id-1);return [s,ids.length,mask.toBase64()];});
 return {domains:outDomains,bits,positive:pos,stages,unsupported:freshOrbits,rows:rows.length};
}
import {readFileSync} from "node:fs";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
import {createHash} from "node:crypto";
import {inflateSync} from "node:zlib";
import assert from "node:assert/strict";
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,"base64"));
if(!Uint8Array.prototype.toBase64)Uint8Array.prototype.toBase64=function(){return Buffer.from(this).toString("base64");};
const [source,previous,result,clauses,hostmod,buildmod]=process.argv.slice(2);
const read=p=>JSON.parse(readFileSync(p,"utf8")),inf=s=>inflateSync(Buffer.from(s,"base64")),sha=b=>createHash("sha256").update(b).digest("hex");
const q=read(source),p=read(previous),r=read(result),cs=read(clauses),g=(await import(pathToFileURL(resolve(hostmod)).href)).sampleNativeData(q.original_coordinate_catalogue,[]);
const rows=(await import(pathToFileURL(resolve(buildmod)).href)).rebuildScopedNativeTables(g,q.original_coordinate_catalogue,p.signed_domains);
const old=inf(q.baseline_mask_zlib_base64),pre=inf(p.positive_zlib_base64);
assert.equal(sha(old),q.baseline_mask_sha256);assert.equal(sha(pre),p.positive_sha256);
const out=projectNativeCorpus(g,rows,p.signed_domains,old,pre,q.independent_results.filter(x=>x.terminal).map(x=>[x.d,x.t]),r.signed_edges,q.independent_results.filter(x=>!x.terminal&&x.implied.length).map(x=>[x.d*2187+x.t,x.implied]),cs.signed_obstructions.map(c=>c.assignments.map(([d,t])=>d*2187+t)));
assert.equal(out.rows,r.final_native_rows);assert.deepEqual(out.domains,r.signed_domains);assert.deepEqual(out.stages,r.stages);
assert.equal(sha(out.bits),r.global_signed_sha256);assert.equal(sha(out.positive),r.positive_sha256);
assert.equal(sha(inf(r.global_zlib_base64)),r.global_signed_sha256);assert.equal(sha(inf(r.positive_zlib_base64)),r.positive_sha256);
console.log(JSON.stringify({before:p.native_rows,after:out.rows,global:r.global_signed_cells,unavailable_long_orbits:out.unsupported.map(x=>[x.d,x.t]),negative_sha256:sha(out.bits),positive_sha256:sha(out.positive)}));
