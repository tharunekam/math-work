/** Emit independently replayed deletion witnesses for the ordinary-kernel checker. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {endCatalogue} from './suffix14.mjs';
import {numericTriple,popcount} from './prefix_maxima.mjs';

function makeMixedForest(available,population,threshold,tails) {
  const rules=[];
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    const coordinates=[a,a+d,a+2*d,a+3*d];let early=0,late=0;
    for(const i of coordinates)if(i<22)early|=1<<i;else late|=1<<(i-22);
    if(early)rules.push({a,d,early,late,points:coordinates.filter(i=>i<22)});
  }
  rules.sort((l,r)=>l.points.length-r.points.length || l.d-r.d || l.a-r.a);
  const result={available,population,threshold,trees:[],counts:{branches:0,leaves:0,distinct:0,deletions:[0,0,0,0,0]}};
  for(const tail of tails){
    const rowbank=rules.filter(r=>(r.late&tail)===r.late);
    const seen=new Map(),nodes=[];let fits=false;
    function visit(m){
      if(seen.has(m))return seen.get(m);
      let reason=0;
      if(popcount(m)>threshold){
        const hit=rowbank.find(r=>(r.early&m)===r.early);
        if(!hit){fits=true;return -1;}
        for(const i of hit.points)if(visit(m^(1<<i))<0)return -1;
        // For positive codes, the original physical progression starts at
        // (code-1)%45 and has common difference 1+(code-1)/45.
        reason=1+hit.a+45*(hit.d-1);
        result.counts.branches++;result.counts.deletions[hit.points.length]++;
      }else result.counts.leaves++;
      const id=nodes.length;nodes.push([m,reason]);seen.set(m,id);return id;
    }
    if(visit(available)<0||fits)throw Error('actual unexcluded candidate in density '+population+' tail '+tail);
    result.counts.distinct+=nodes.length;result.trees.push([tail,nodes]);
  }
  return result;
}
function replayMixedForest(packet,tails) {
  if(packet.trees.length!==tails.length)throw Error('incomplete density layer');
  let checked=0;
  for(let j=0;j<tails.length;j++){const [t,nodes]=packet.trees[j];
    if(t!==tails[j]||popcount(t)!==packet.population)throw Error('different physical tail');
    const proved=new Set();
    for(const [m,code] of nodes){
      if(proved.has(m))throw Error('repeated state');
      const bits=[...BigInt(m).toString(2)].filter(x=>x==='1').length;
      if(code===0){if(bits>packet.threshold)throw Error('unproved cardinality leaf');}
      else{
        const a=(code-1)%45,d=1+Math.floor((code-1)/45);
        if(a+3*d>=45||d<=0)throw Error('progression outside the board');
        const full=BigInt(m)+(BigInt(t)<<22n);
        for(let i=a;i<=a+3*d;i+=d){
          if((full&(1n<<BigInt(i)))===0n)throw Error('unused site in obstruction');
          if(i<22 && !proved.has(m-2**i))throw Error('missing child');
        }
      }
      proved.add(m);checked++;
    }
    if(nodes.at(-1)?.[0]!==packet.available)throw Error('wrong root');
  }
  return checked;
}

const manifest=JSON.parse(readFileSync(new URL('mixed-layers.json',import.meta.url)));
const root=process.argv[2], catalogue=endCatalogue(), digest={}, ban=numericTriple();
assert(root);
for(const {p,w,a,min,states} of manifest.cases) {
  assert.equal(a,(2**22-1)^ban(w));
  assert.equal(BigInt(w).toString(2).replaceAll('0','').length,p);
  let total=0;
  for(let n=14;n>=min;n--){
    const physical=makeMixedForest(a,n,41-p-n-1,catalogue[n]);
    total+=replayMixedForest(physical,catalogue[n]);
    assert.deepEqual(physical.counts,manifest.counts[w+'/'+n]);
    for(let key=0;key<32;key++){
      const entries=physical.trees.filter(([tail])=>tail%32===key)
        .map(([tail,nodes])=>[tail,nodes.reverse()]);
      if(!entries.length)continue;
      const path='case-'+w+'/density-'+n+'/prefix-'+String(key).padStart(2,'0')+'.jsonl';
      const data=entries.map(e=>JSON.stringify(e)).join('\n')+'\n';
      digest[path]=createHash('sha256').update(data).digest('hex');
      mkdirSync(dirname(join(root,path)),{recursive:true});
      writeFileSync(join(root,path),data);
    }
  }
  assert.equal(total,states);
}
assert.deepEqual(digest,manifest.sha256);
console.log(JSON.stringify({states:manifest.cases.map(c=>c.states),files:Object.keys(digest).length}));
