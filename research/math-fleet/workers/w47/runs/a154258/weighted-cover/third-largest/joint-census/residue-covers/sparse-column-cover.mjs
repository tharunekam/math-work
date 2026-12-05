#!/usr/bin/env node
import {readFileSync} from "node:fs";
import {resolve} from "node:path";
import {fileURLToPath} from "node:url";

// This is a sound exclusion test. A positive answer can include the sparse-column relaxation.
function coverColumns(N,columns,wildcardBudget,opts={}) {
  const start=Date.now();
  let nodes=0,cuts=0,injective=0,individual=0;
  function visit(rows,ids,w) {
    if (++nodes>(opts.maxNodes??1e7) || (opts.ms && Date.now()-start>opts.ms))
      throw new Error("bound="+nodes+",cuts="+cuts);
    const n=rows.length, active=[],mapped=[],mult=[],hist=[],allow=[];
    if (n<=w) return true;
    for (const id of ids) {
      const c=columns[id],v=new Uint16Array(n); for(let i=0;i<n;i++)v[i]=c.entries[rows[i]];
      const count=new Uint16Array(c.width);
      let cap=0;
      for (const k of v) {const u=++count[k];if(u>cap)cap=u;}
      if (cap<=(opts.smallcap??1)) {
        ++injective;
        w+=cap;if (w>=n) return true;
      } else {
        active.push(id);mapped.push(v);mult.push(count);
        hist.push(new Uint32Array(c.width));allow.push(new Uint8Array(c.width).fill(1));
      }
    }
    if (!active.length) return false;
    const K=active.length,weight=new Uint32Array(n).fill(256),load=new Uint16Array(n);
    const peak=new Uint32Array(K),weightCount=new Uint16Array(4097);
    for (let k=0;k<(opts.rounds??32);++k) {
      load.fill(0);weightCount.fill(0);
      let total=0,capacity=0;
      for (const v of weight) { total+=v; ++weightCount[v]; }
      if (w) {
        let threshold=4096,ties=w;
        while (threshold>0 && weightCount[threshold]<ties) ties-=weightCount[threshold--];
        for (let i=0;i<n;i++) {
          if (weight[i]>threshold || (weight[i]===threshold && ties-->0)) {
            capacity+=weight[i]; ++load[i];
          }
        }
      }
      for (let j=0;j<K;++j) {
        const h=hist[j],v=mapped[j],ok=allow[j];
        h.fill(0);
        for (let i=0;i<n;++i) h[v[i]]+=weight[i];
        let best=-1;
        for (let k=0;k<h.length;++k) if (ok[k]&&(best<0||h[k]>h[best])) best=k;
        if (best<0) { ++cuts;return false; }
        peak[j]=h[best];capacity+=peak[j];
        for (let i=0;i<n;++i) if (v[i]===best) ++load[i];
      }
      if (capacity<total) { ++cuts;return false; }
      for (let j=0;j<K;++j) {
        const h=hist[j],ok=allow[j],rest=capacity-peak[j];
        for (let k=0;k<h.length;++k) if (rest+h[k]<total) ok[k]=0;
      }
      if (k+1===(opts.rounds??32) || (k===0 && capacity>2*total)) break;
      for (let i=0;i<n;++i) {
        if (!load[i]) weight[i]=Math.min(4096,weight[i]+Math.max(1,weight[i]>>2));
        else if (load[i]>1) weight[i]=Math.max(4,Math.floor(4*weight[i]/(3+load[i])));
      }
    }
    let pivot=-1,options;
    for (let j=0;j<K;++j) {
      const choices=[],inc=mult[j],ok=allow[j];
      let any=false,one=false;
      for (let k=0;k<inc.length;++k) if (ok[k]) {
        any=true;
        if (inc[k]>1) choices.push(k);
        else if (inc[k]===1) one=true;
      }
      if (!any) { ++cuts;return false; }
      if (one || !choices.length) choices.push(-1);
      if (pivot<0 || ((opts.pivot??"low")==="low" ? active[j]<active[pivot] : ((opts.pivot==="peak" ? peak[j]/Math.log2(1+choices.length)>peak[pivot]/Math.log2(1+options.length) : (choices.length<options.length||(choices.length===options.length&&peak[j]>peak[pivot])))))) {
        pivot=j;options=choices;
      }
    }
    const next=active.filter((_,index)=>index!==pivot),v=mapped[pivot],h=hist[pivot];
    options.sort((a,b)=>(b<0?0:h[b])-(a<0?0:h[a]));
    for (const k of options) {
      if (k<0) {
        ++individual;
        if (visit(rows,next,w+1)) return true;
      } else { const s=new Uint16Array(n-mult[pivot][k]);let z=0;for(let i=0;i<n;i++)if(v[i]!==k)s[z++]=rows[i];if(visit(s,next,w))return true;}
    }
    return false;
  }
  const feasible=visit(Uint16Array.from({length:N},(_,i)=>i),Array.from({length:columns.length},(_,i)=>i),wildcardBudget);
  return {feasible,nodes,cuts,injective,individual};
}

export {coverColumns};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
const tokens=readFileSync(0,"utf8").trim().split(/\s+/);
let at=0;
function next() {
  const t=tokens[at++];
  if (!t || !/^[0-9]+$/.test(t)) throw Error("expected a nonnegative integer");
  const n=Number(t);
  if (!Number.isSafeInteger(n)) throw Error("integer overflow");
  return n;
}
const rowCount=next(),columnCount=next(),wildcards=next();
if (rowCount===0 || rowCount>65535 || columnCount>65534) throw Error("unsupported matrix size");
const columns=[];
for (let j=0;j<columnCount;j++) {
  const width=next();
  if (!width || width>65535) throw Error("unsupported column width");
  const entries=new Uint16Array(rowCount);
  for (let i=0;i<rowCount;i++) {
    const v=next();
    if (v>=width) throw Error("label out of range");
    entries[i]=v;
  }
  columns.push({width,entries});
}
if(at!==tokens.length)throw Error("trailing input");
function coverWithPrefix(rows, columns, wildcardBudget, depth) {
  if (depth===0) return coverColumns(rows,columns,wildcardBudget,{rounds:24,smallcap:4,pivot:"peak"});
  const [column,...tail]=columns;
  if (!column) throw Error("split depth exceeds column count");
  const result={feasible:false,nodes:1,cuts:0,injective:0,individual:0};
  for (let value=0;value<column.width;value++) {
    const remaining=[];
    for (let i=0;i<rows;i++) if (column.entries[i]!==value) remaining.push(i);
    const restricted=tail.map(c=>({width:c.width,entries:Uint16Array.from(remaining,i=>c.entries[i])}));
    const child=coverWithPrefix(remaining.length,restricted,wildcardBudget,depth-1);
    for (const key of ["nodes","cuts","injective","individual"]) result[key]+=child[key];
    if (child.feasible) { result.feasible=true;return result; }
  }
  return result;
}
const args=process.argv.slice(2);
let result;
if(args.length===1 && args[0]==="--split-two"){
  result=coverWithPrefix(rowCount,columns,wildcards,2);
}else{
  if(args.length!==0 && (args.length!==4 || args[0]!=="--rounds" || args[2]!=="--sparse-cap")) throw Error("unknown solver option");
  const rounds=args.length?Number(args[1]):8, cap=args.length?Number(args[3]):8;
  if(!Number.isInteger(rounds)||rounds<1||rounds>256||!Number.isInteger(cap)||cap<1||cap>65535) throw Error("invalid solver parameters");
  result=coverColumns(rowCount,columns,wildcards,{rounds,smallcap:cap,pivot:"peak"});
}
process.stdout.write(JSON.stringify(result)+"\n");

}
