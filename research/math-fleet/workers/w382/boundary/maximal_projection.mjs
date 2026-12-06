/** Enumerate the maximal early masks that exclude a dense 45-site right half. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {maskCapacities} from '../census/catalogue_search.mjs';
import {physicalWords} from '../census/physical_words.mjs';
import {boundaryPrefixMax,numericTriple,popcount,projectionSummary} from './prefix_maxima.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const sha=b=>createHash('sha256').update(b).digest('hex');
const caps=read('../census/maxima-through-45.json').caps;

function physicalRejection(early,threshold,caps,subproblemLimit=3000) {
  const width=45, rules=Array.from({length:width},()=>[]);
  const bits=Array.from({length:width},(_,i)=>i<32?[1<<i,0]:[0,1<<(i-32)]);
  for(let third=0;third<width;third++)for(let d=1;2*d<=third&&third+d<width;d++){
    let lo=0,hi=0;for(const i of [third-2*d,third-d,third]){lo|=bits[i][0];hi|=bits[i][1];}
    rules[third].push([lo,hi,...bits[third+d]]);
  }
  function search(i,lo,hi,bl,bh,need){
    if(!need)throw Error("physical projection admitted a forbidden target");
    if(i===width||caps[width-i]<need)return [1,1,0];
    let [nodes,pieces,joins]=search(i+1,lo,hi,bl,bh,need);
    const [l,h]=bits[i];
    if(!(bl&l)&&!(bh&h)){
      const nl=lo|l,nh=hi|h;let nbl=bl,nbh=bh;
      for(const [tl,th,el,eh] of rules[i])if((nl&tl)===tl&&(nh&th)===th){nbl|=el;nbh|=eh;}
      const [n,u,j]=search(i+1,nl,nh,nbl,nbh,need-1);nodes+=n;pieces+=u;joins+=j;
    }
    nodes++;
    if(nodes<=subproblemLimit){return [nodes,1,0];}
    return [nodes,pieces,joins+1];
  }
  const [nodes,units,joins]=search(0,0,0,(2**22-1)^early,0,threshold);
  return {early,threshold,nodes,units,joins};
}
const size=2**22, full=size-1, alpha=maskCapacities(20), mx=new Uint8Array(size);let nodes=0;
for(let start=0;start<size;start+=65536){const r=boundaryPrefixMax({start,stop:start+65536},alpha);mx.set(r.maxima,start);nodes+=r.nodes;}
if(sha(mx)!==read('prefix-maxima.json').maxima_digest)throw Error('right projection differs');
const bank=projectionSummary(mx),ban=numericTriple(),all={},long={};
for(const p of [21,22]){
const t=41-p,live=bank.bits[t-19];const occ=new Uint32Array(size),hits=new Uint32Array(size),max=[],physmax=[];
function left(w){const a=full^ban(w);if(!live[a])occ[a]++;}
physicalWords(p,left);
hits.set(occ);for(let step=1;step<size;step*=2)for(let base=0;base<size;base+=2*step)for(let j=base+step;j<base+2*step;j++)hits[j]+=hits[j-step];
const dp=new Uint8Array(size);for(let m=full;m>=0;m--){if(live[m])continue;let maximal=true,hasUpper=false;for(let bits=full^m;bits;bits&=bits-1){const sup=m|(bits&-bits);if(!live[sup])maximal=false;if(dp[sup])hasUpper=true;}
if(maximal)max.push(m);if(occ[m]&&!hasUpper)physmax.push(m);dp[m]=Number(hasUpper||!!occ[m]);}
const sizeHist=Array(23).fill(0),hSize=Array(23).fill(0);for(const m of max)sizeHist[popcount(m)]++;for(const m of physmax)hSize[popcount(m)]++;
const relevant=max.filter(m=>hits[m]);const sorted=relevant.sort((l,r)=>hits[r]-hits[l]||l-r);
const remaining=new Uint32Array(occ);let rest=hits[full],cumulative=0;const selected=[];
for(const m of sorted){let count=0;for(let q=m;;q=(q-1)&m){count+=remaining[q];if(q===0)break;}if(!count)continue;
 selected.push([m,count]);for(let q=m;;q=(q-1)&m){remaining[q]=0;if(q===0)break;}rest-=count;cumulative+=count;}
if(rest!==0||cumulative!==hits[full])throw Error('incomplete maximal extension');
all[p]={target:t,full_covered:cumulative,complete_available:size-bank.upward[t-19],physical_distinct:occ.reduce((s,c)=>s+Number(c>0),0),maximal_shapes:max.length,relevant_maxima:sorted.length,physical_maxima:physmax.length,ordered_greedy:selected.length,first:selected.slice(0,12),maxima_population:sizeHist,physical_maxima_population:hSize,cumulative_top:[1,10,25,100,250,500].map(j=>[j,selected.slice(0,j).reduce((s,entry)=>s+entry[1],0)])};
long[p]={max,physmax,selected};
}
assert.deepEqual({nodes,populations:all},read('maximal-projection.json'));
for(const p of [21,22])assert.deepEqual(long[p].selected.slice(0,32).map(([m,n])=>({...physicalRejection(m,41-p,caps),new_physical_left:n})),read('maximal-first32.json')[p]);
console.log(JSON.stringify({nodes,populations:all},null,2));