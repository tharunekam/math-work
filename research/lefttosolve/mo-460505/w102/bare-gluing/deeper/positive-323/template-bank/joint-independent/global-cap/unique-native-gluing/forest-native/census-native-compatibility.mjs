export function projectNativeNeighbors(g, domains, oldClauses, newClauses, focus) {
  const N = 2187;
  const canonical = (d,t) => Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]) * N + t;
  const original = new Set([N,...g.initial.map(h=>canonical(h.axes[0],h.t))]);
  const rows = domains.flat();
  const words = Math.ceil(rows.length / 32);
  const longAxes = new Map(), shortAxes = new Map(), secondSecants = new Map();
  const byLiteral = new Map(), optional = [], tangents = [], ranges = [];
  let start=0;
  for (const group of domains) { ranges.push([start,start+group.length]); start+=group.length; }
  function setPosting(map,key,i) {
    let bits=map.get(key);if(!bits){bits=new Uint32Array(words);map.set(key,bits);}
    bits[i>>5]|=1<<(i&31);
  }
  function countBits(v) {
    v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);
    return (((v+(v>>>4))&0x0F0F0F0F)*0x01010101)>>>24;
  }
  for(let i=0;i<rows.length;i++) {
    const h=rows[i],keys=[...new Set(h.cells.map(([d,t])=>canonical(d,t)).filter(k=>!original.has(k)))];
    if(keys.length!==6)throw Error('invalid native sign count');
    optional.push(keys);
    for(const k of keys){if(!byLiteral.has(k))byLiteral.set(k,[]);byLiteral.get(k).push(i);}
    for(const [d,t] of h.cells)setPosting(t?longAxes:shortAxes,d,i);
    const short=[...new Set([1,...h.short])],sec=new Set();
    for(let a=0;a<short.length;a++)for(let b=0;b<a;b++)
      for(const w of [g.rep[g.add(short[a],short[b])],g.rep[g.sub(short[a],short[b])]])sec.add(w);
    if(short.some(d=>sec.has(d)))throw Error('input already violates the short cap');
    if(focus.has(h.support+':'+h.id))tangents[i]=[...sec];
    for(const d of sec)setPosting(secondSecants,d,i);
  }
  const old=oldClauses.map(C=>C.filter(k=>!original.has(k)));
  const recent=newClauses.map(C=>C.filter(k=>!original.has(k)));
  function indexClauses(cs){const ranges=new Map();for(let j=0;j<cs.length;j++)for(const k of cs[j]){if(!ranges.has(k))ranges.set(k,[]);ranges.get(k).push(j);}return ranges;}
  const ixOld=indexClauses(old),ixNew=indexClauses(recent);
  function markClauses(blocked,keys,cs,index) {
    const touched=new Set();for(const k of keys)for(const j of index.get(k)||[])touched.add(j);
    for(const c of touched){
      const remain=cs[c].filter(k=>!keys.includes(k));
      if(!remain.length)throw Error('source table violates a clause without a partner');
      remain.sort((a,b)=>(byLiteral.get(a)?.length||0)-(byLiteral.get(b)?.length||0));
      for(const j of byLiteral.get(remain[0])||[])if(remain.every(k=>optional[j].includes(k)))blocked[j>>5]|=1<<(j&31);
    }
  }
  function allowedPerSupport(blocked){
    return ranges.map(([first,end])=>{
      let n=0;
      for(let w=first>>5; w<=((end-1)>>5);w++){
        const low=w===(first>>5)?~((2**(first&31))-1):0xffffffff;
        const hi=w===((end-1)>>5)&&end%32 ? 2**(end%32)-1 : 0xffffffff;
        n+=countBits((~blocked[w])&low&hi);
      }
      return n;
    });
  }
  const result=[];
  for(let i=0;i<rows.length;i++){
    const A=rows[i];if(!focus.has(A.support+':'+A.id))continue;
    const blocked=new Uint32Array(words);
    function forbid(mask){if(mask)for(let j=0;j<words;j++)blocked[j]|=mask[j];}
    for(const [d,t]of A.cells) {
      forbid(longAxes.get(d));if(t)forbid(shortAxes.get(d));
    }
    for(const d of tangents[i])forbid(shortAxes.get(d));
    for(const d of [1,...A.short])forbid(secondSecants.get(d));
    markClauses(blocked,optional[i],old,ixOld);
    const oldCounts=allowedPerSupport(blocked);oldCounts[A.support]=1;
    markClauses(blocked,optional[i],recent,ixNew);
    const newCounts=allowedPerSupport(blocked);newCounts[A.support]=1;
    const min=Math.min(...newCounts.filter((n,s)=>s!==A.support));
    const tight=newCounts.map((n,s)=>[s,n]).filter(([s,n])=>s!==A.support&&n===min);
    const tightDetails=tight.map(([s,n])=>{const ids=[];for(let j=ranges[s][0];j<ranges[s][1];j++)if(!(blocked[j>>5]&(1<<(j&31))))ids.push(rows[j].id);return[s,n,n<=12?ids:null];});
    result.push({source:[A.support,A.id],previous:oldCounts,remaining:newCounts,tight:tightDetails});
  }
  if(result.length!==focus.size)throw Error('missing source native row');
  return result;
}

import {readFileSync,writeFileSync} from 'node:fs';
import {resolve,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
import {fileURLToPath} from 'node:url';
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
 const args=process.argv.slice(2);
 if(args.length!==11)throw Error('Expected CFG BANK HOST_MODULE NATIVE_MODULE FOREST PENCIL_DIRECTORY OLD_DIRECTORY DERIVED START END OUTPUT');
 const [cfg,bank,hostPath,modelsPath,forestPath,pencils,earlierDir,derivedPath,lo,hi,out]=args;
 const read=p=>JSON.parse(readFileSync(p,'utf8'));
 const hex=b=>createHash('sha256').update(b).digest('hex');
 const cat=read(cfg).coordinate_catalogue, original=read(bank);
 if(original.global_signed_sha256!=='956a754fee963bbf01c4795194cee9f7db2570009b4dff1a2ea230b5ddf9c7ae')throw Error('incorrect native starting catalogue');
 const {sampleNativeData}=await import(pathToFileURL(resolve(hostPath))),{rebuildScopedNativeTables}=await import(pathToFileURL(resolve(modelsPath)));
 const g=sampleNativeData(cat,[]), domains=rebuildScopedNativeTables(g,cat,original.signed_domains).map(t=>t.filter(h=>!(h.support===0&&h.id===189)&&!(h.support===1&&h.id===1492)));
 const all=domains.flat();if(all.length!==59985)throw Error('incorrect retained native population');
 const can=(d,t)=>Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)])*2187+t;
 const manifest=read(derivedPath),files=[forestPath,...['001','002','003'].map(n=>join(pencils,'native4662-bare-signed-clauses-'+n+'.json'))];
 if(manifest.source_files.some((v,i)=>v[1]!==hex(readFileSync(files[i]))))throw Error('physical signed source differs');
 const fresh=read(forestPath).records.map(r=>r.extra_signed_families.map(([d,t])=>can(d,t))).concat(...files.slice(1).map(f=>read(f).rows.map(r=>r.cells)),manifest.derived_binary_exclusions.map(r=>r.literals));
 const old=[];for(let i=0;i<8453;i+=400){const r=read(join(earlierDir,'signed-closure-clauses-'+i+'.json'));if(r.start!==i)throw Error('incorrect partition');old.push(...r.rows.map(x=>x.cells));}
 if(old.length!==8453||fresh.length!==655)throw Error('incomplete clauses');
 const start=Number(lo),end=Number(hi);if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||start>=end||end>all.length)throw Error('invalid range');
 const focus=new Set(all.slice(start,end).map(h=>h.support+':'+h.id));const data=projectNativeNeighbors(g,domains,old,fresh,focus);
 const early=Array.from({length:36},()=>Array(36).fill(0)),later=early.map(v=>v.slice()),least=Array.from({length:36},()=>Array(36).fill(null));
 const raw=Buffer.alloc(data.length*148);let ptr=0,changed=0,total=0;
 for(const d of data){const [s,id]=d.source;raw.writeUInt16LE(s,ptr);raw.writeUInt16LE(id,ptr+2);ptr+=4;for(const v of [d.previous,d.remaining])for(const n of v){raw.writeUInt16LE(n,ptr);ptr+=2;}
  let any=false;for(let j=0;j<36;j++){if(s===j)continue;early[s][j]+=d.previous[j];later[s][j]+=d.remaining[j];const diff=d.previous[j]-d.remaining[j];if(diff<0)throw Error('negative delta');total+=diff;any||=diff>0;
   const t=least[s][j];if(!t||d.remaining[j]<t[0])least[s][j]=[d.remaining[j],id];}
  if(any)changed++;
 }
 writeFileSync(out,JSON.stringify({lo:start,hi:end,rows:data.length,changed,ordered_lost:total,old:early,fresh:later,least,encoded_sha256:hex(raw)})+'\n',{flag:'wx'});
}
