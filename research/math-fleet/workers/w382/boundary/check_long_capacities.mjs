/** Reproduce the finite capacity proof for every long availability mask reachable
 * before either original half-population decision. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {exactCap23} from './raw_split.mjs';

function makeFlexibleScore(caps,fullCaps,parity=false){
  const memo=new Map();
  let hits=0,misses=0,parityCuts=0;
  function score(raw){
    if(raw<1048576)return caps[raw];
    if(memo.has(raw)){hits++;return memo.get(raw);}
    misses++;
    let v=raw;
    while(v%2===0)v/=2;
    if(v!==raw){const r=score(v);memo.set(raw,r);return r;}
    const n= Math.floor(Math.log2(v))+1;
    const best=new Uint8Array(n+1);
    const tails=new Float64Array(n);
    tails[0]=v;
    for(let j=1;j<n;j++)tails[j]=Math.floor(tails[j-1]/2);
    for(let r=1;r<=n;r++){
      let m=fullCaps[r];
      if(r<=20)m=Math.min(m,caps[v%(2**r)]);
      else for(let k=1;k<=20;k++){const value=best[r-k]+caps[(tails[r-k]|0)&((1<<k)-1)];if(value<m)m=value;}
      best[r]=m;
    }
    let out=best[n];
    if(parity){
      let side0=0,side1=0;
      for(let j=0;j<n;j+=2){const q=tails[j]%4;side0+=(q&1)*2**(j/2);side1+=(q>>>1)*2**(j/2);}
      const alt=score(side0)+score(side1);if(alt<out){out=alt;parityCuts++;}
    }
    memo.set(v,out);return out;
  }
  return {score,stats:()=>({unique:memo.size,hits,misses,parityCuts})};
}

function collectLongCaps(demand,rank){
  const stats=Array.from({length:46},()=>({calls:0,closed:0}));
  const words=new Set();
  const deps=Array.from({length:45},()=>[]);
  for(let a=0;a<45;a++)for(let d=1;a+3*d<45;d++){
    const p=a+d;
    let l=0,h=0;for(const k of [a+2*d,a+3*d]){if(k<32)l|=1<<k;else h|=1<<(k-32);}
    deps[p].push([l,h,a<32?1<<a:0,a<32?0:1<<(a-32)]);
  }
  function visit(n,lo,hi,bl,bh,k){
    if(n<=20 || k<=0)return;
    const st=stats[n];st.calls++;
    const mask=(2**n-1)-(((bl>>>0)+bh*2**32)%(2**n));
    words.add(mask);
    if(rank[n]<k){st.closed++;return;}
    visit(n-1,lo,hi,bl,bh,k);
    const j=n-1,bit=1<<(j%32);if((j<32?bl:bh)&bit)return;
    let nbl=bl,nbh=bh;
    for(const [l,h,x,y] of deps[j])if((lo&l)===l&&(hi&h)===h){nbl|=x;nbh|=y;}
    visit(n-1,j<32?lo|bit:lo,j<32?hi:hi|bit,nbl,nbh,k-1);
  }
  visit(45,0,0,0,0,demand);return {words:Array.from(words).sort((a,b)=>a-b),stats};
}

function exactPhysicalCaps(cases,table,fullCaps){
  const quick=makeFlexibleScore(table,fullCaps,true);
  const rules=Array.from({length:45},()=>[]);
  for(let a=0;a<45;a++)for(let d=1;a+3*d<45;d++){
    let lo=0,hi=0;
    for(const j of [a+2*d,a+3*d]){if(j<32)lo|=1<<j;else hi|=1<<(j-32);}
    rules[a+d].push([lo,hi,a<32?1<<a:0,a<32?0:1<<(a-32)]);
  }
  const pows=Array.from({length:46},(_,n)=>2**n);
  const threshold=2**23;
  return cases.map(original=>{
    const width=Math.floor(Math.log2(original))+1,upper=quick.score(original);
    if(!original)throw Error('unexpected empty original');
    let visited=0;
    function search(n,allowed,lo,hi,k){
      visited++;
      if(k===0)return (lo>>>0)+hi*2**32;
      const cap=allowed<threshold?table[allowed]:quick.score(allowed);
      if(cap<k)return -1;
      const j=n-1,bit=pows[j];
      if(allowed<bit)return search(j,allowed,lo,hi,k);
      const lower=allowed-bit;let bannedLo=0,bannedHi=0;
      for(const [l,h,x,y] of rules[j])if((l&lo)===l&&(h&hi)===h){bannedLo|=x;bannedHi|=y;}
      const sites=((~bannedLo & (lower|0))>>>0)+((~bannedHi & Math.floor(lower/pows[32]))>>>0)*pows[32];
      const mark=1<<(j%32);
      const yes=search(j,sites,j<32?lo|mark:lo,j<32?hi:hi|mark,k-1);
      if(yes!==-1)return yes;
      return search(j,lower,lo,hi,k);
    }
    const refuted=[];
    for(let k=upper;k>=0;k--){
      const before=visited,witness=search(width,original,0,0,k);
      if(witness===-1){refuted.push(visited-before);continue;}
      const w=BigInt(witness);
      if((w&BigInt(original))!==w||w.toString(2).replaceAll('0','').length!==k)throw Error('witness support');
      for(let d=1n;3n*d<BigInt(width);d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))throw Error('witness geometry');
      return {word:original,width,upper,cap:k,witness,refuted,visits:visited};
    }
    throw Error('missing empty set');
  });
}

function deletionProof(cases, cap, ranks){
  const flex=makeFlexibleScore(cap,ranks,false);
  const done=new Map(),leaves=new Map(),rows=[];
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    const points=[a,a+d,a+2*d,a+3*d];let l=0,h=0;
    for(const p of points){if(p<32)l|=1<<p;else h|=1<<(p-32);}
    rows.push([a,d,l,h,points.map(p=>2**p)]);
  }
  function prove(w,k){
    if(done.has(w)&&done.get(w).bound<=k)return;
    if(leaves.has(w)&&leaves.get(w)<=k)return;
    const upper=flex.score(w);
    if(upper<=k){leaves.set(w,upper);return;}
    const lo=w|0,hi=Math.floor(w/2**32);
    let best,quality=100;
    for(const row of rows){
      if((lo&row[2])!==row[2] || (hi&row[3])!==row[3])continue;
      let excess=0;
      for(const bit of row[4]){
        const child=w-bit;
        if((done.get(child)?.bound??Infinity)>k && flex.score(child)>k)excess++;
      }
      if(excess<quality){quality=excess;best=row;if(!quality)break;}
    }
    if(!best)throw Error('no progression in unsupported capacity '+w+','+k);
    for(const bit of best[4])prove(w-bit,k);
    done.set(w,{word:w,bound:k,a:best[0],d:best[1]});
  }
  for(const c of cases)prove(c.word,c.cap);
  return {branches:Array.from(done.values()).sort((a,b)=>a.word-b.word),leaves:Array.from(leaves,([word,bound])=>({word,bound})).sort((a,b)=>a.word-b.word)};
}

const read = file => readFileSync(new URL(file,import.meta.url),'utf8');
const ranks=JSON.parse(read('../census/maxima-through-45.json')).caps;
const summary=JSON.parse(read('matrix/long-capacities.json'));
const corpus=collectLongCaps(19,ranks);
assert.equal(corpus.stats.reduce((s,v)=>s+v.calls,0),summary.all_descending_search_states);
const local=exactCap23(), exact=exactPhysicalCaps(corpus.words,local,ranks);
const serialize=(rows,keys)=>rows.map(r=>keys.map(k=>r[k]).join('\t')).join('\n')+'\n';
assert.equal(serialize(exact,['word','cap','witness']),read('matrix/long-capacities.tsv'));
const certified=deletionProof(exact,local,ranks);
assert.equal(serialize(certified.branches,['word','bound','a','d']),read('matrix/long-deletions.tsv'));
assert.equal(serialize(certified.leaves,['word','bound']),read('matrix/long-terminals.tsv'));
console.log(JSON.stringify({masks:exact.length,deletions:certified.branches.length,terminals:certified.leaves.length}));
