'use strict';

function generate(catalogue) {
  const pairs=[], triples=[], tp=[], pidx=Array.from({length:12},()=>[]);
  for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){
    pidx[i][j]=pairs.length;pairs.push((1<<i)|(1<<j));
    for(let k=j+1;k<12;k++)triples.push((1<<i)|(1<<j)|(1<<k));
  }
  for(const t of triples)tp.push(pairs.map((p,j)=>(p&t)===p?j:-1).filter(j=>j>=0));
  const shapes={},subsets={3:[],4:[],5:[]},allOpts=new Map();
  function list(n,Z,start){
    if(Z.length<n){for(let i=start;i<=12-n+Z.length;i++)list(n,Z.concat(i),i+1);return;}
    const mask=Z.reduce((m,v)=>m|(1<<v),0),ps=pairs.map((p,i)=>(p&mask)===p?i:-1).filter(i=>i>=0);
    const ts=triples.map((t,j)=>(t&mask)===t?j:-1).filter(j=>j>=0);
    const tri=ts.map(k=>ps.reduce((a,p,l)=>tp[k].includes(p)?a|(1<<l):a,0));
    const s={mask,ps,ts,tri,n};shapes[mask]=s;subsets[n].push(s);
  }
  for(const n of [3,4,5])list(n,[],0);
  function minimumCover(s,pattern){
    const key=s.n*1024+pattern;
    if(!pattern)return 0;if(allOpts.has(key))return allOpts.get(key);let k=31-Math.clz32(pattern&-pattern);
    let best=99;for(let j=0;j<s.ps.length;j++)if((s.tri[k]>>j)&1){let left=pattern;for(let i=0;i<s.ts.length;i++)if((s.tri[i]>>j)&1)left&=~(1<<i);
      best=Math.min(best,1+minimumCover(s,left));}allOpts.set(key,best);return best;
  }
  function packed(bits,cd,D) {
    const floor=Array.from(cd,x=>Math.max(0,4-x)),start=floor.reduce((a,b)=>a+b,0);
    if(start>D)return [];const needs=[];
    for(const n of [3,4,5]){
      for(const s of subsets[n]){let pattern=0;for(let i=0;i<s.ts.length;i++)pattern|=bits[s.ts[i]]<<i;if(n===3&&!pattern)continue;
        const top=s.ps.length-minimumCover(s,pattern);let v=-5*top;
        for(let p of s.ps)v+=9-cd[p]-floor[p];if(v>0)needs.push({s,v});}
      for(let mode=0;mode<4;mode++){const usable=needs.slice();usable.sort((a,b)=> mode===0?b.v-a.v||a.s.ps.length-b.s.ps.length:mode===1?b.v/b.s.ps.length-a.v/a.s.ps.length:mode===2?a.s.ps.length-b.s.ps.length||b.v-a.v:b.v-a.v||b.s.ps.length-a.s.ps.length);
        const used=new Uint8Array(66),w=[];let cost=start;
        for(const t of usable){if(t.s.ps.some(i=>used[i]))continue;for(let p of t.s.ps)used[p]=1;w.push(t.s.mask);cost+=t.v;if(cost>D)return w;}
      }
    }
    return null;
  }
  function value(bits,cd,blocks) {
    let v=cd.reduce((a,x)=>a+Math.max(0,4-x),0);
    for(let mask of blocks){const s=shapes[mask];let pat=0;for(let i=0;i<s.ts.length;i++)pat|=bits[s.ts[i]]<<i;
      v-=5*(s.ps.length-minimumCover(s,pat));for(let p of s.ps)v+=9-cd[p]-Math.max(0,4-cd[p]);}
    return v;
  }
  let packets=[],fixes=[],n=0,oldDirect=0;
  for(let e of [134,135,136]){
    const rows=catalogue['s12e'+e],D=e-129;
    for(let start=0;start<rows.length;start+=1000){let stop=Math.min(rows.length,start+1000),cert=[];
      for(let r=start;r<stop;r++){let bits=Array.from(rows[r],Number),cd=new Int16Array(66);for(let j=0;j<220;j++)if(bits[j])for(let p of tp[j])cd[p]++;
        const w=packed(bits,cd,D);if(!w||value(bits,cd,w)<=D)throw Error('failed base '+e+'/'+r);cert.push(w);
        if(e===134){for(let j=0;j<220;j++)if(bits[j]){n++;bits[j]=0;for(let p of tp[j])cd[p]--;if(value(bits,cd,w)<=4){let fresh=packed(bits,cd,4);if(!fresh||value(bits,cd,fresh)<=4)throw Error('failed child '+r+'/'+j);fixes.push([r,j,fresh]);}else oldDirect++;bits[j]=1;for(let p of tp[j])cd[p]++;}}}
      packets.push({schema:'w67-s12-pair-disjoint-core-cuts-v1',order:12,edge_count:e,first:start,stop,source:'a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4',max_RR_deficit:D,subsets:cert});}
  }return {packets,fixes,n,oldDirect};
}
if(require.main===module){const fs=require('node:fs'),zlib=require('node:zlib'),path=require('node:path'),input=JSON.parse(zlib.gunzipSync(fs.readFileSync(process.argv[2]))),out=process.argv[3];fs.mkdirSync(out,{recursive:true});const r=generate(input);for(let p of r.packets)fs.writeFileSync(path.join(out,'E'+p.edge_count+'-'+p.first+'-'+p.stop+'.json'),JSON.stringify(p)+'\n');fs.writeFileSync(path.join(out,'E133-repairs.json'),JSON.stringify(r.fixes)+'\n');console.log(JSON.stringify({labelled:r.n,inherited:r.oldDirect,repairs:r.fixes.length}));}
