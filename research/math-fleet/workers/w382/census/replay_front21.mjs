/** Recompute exact completions for all possible first twelve sites of a 21-point half. */
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {maskCapacities} from './catalogue_search.mjs';
import {physicalWords} from './physical_words.mjs';

export function censusFront(target,caps,rank,physical,keys,visitWord=null) {
 const width=45,depth=12;
 const powers=Array.from({length:46},(_,i)=>2**i);
 const offsets=Array.from({length:46},(_,i)=>2**Math.max(i-20,0));
 const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 const byThird=Array.from({length:45},(_,p)=>{
   const v=[];
   for(let d=1;2*d<=p && p+d<45;d++){
     let lo=0,hi=0;for(const j of [p-2*d,p-d]){if(j<32)lo|=1<<j;else hi|=1<<(j-32);}
     v.push([lo,hi,p+d<32?1<<(p+d):0,p+d>=32?1<<(p+d-32):0]);
   }return v;
 });
 const mask20=2**20-1;
 function fits(p,bl,bh,need){
   const n=width-p;if(caps[n]<need)return false;
   const open=((~bl)>>>0)+2**32*((~bh)&8191);
   const rest=Math.floor(open/powers[p]),m=rest&mask20;
   if(n<=20)return rank[m]>=need;
   return rank[m]+rank[Math.floor(rest/2**20)]>=need &&
     rank[Math.floor(rest/offsets[n])]+rank[rest%offsets[n]]>=need;
 }
 const expected=new Uint32Array(2**depth);
 physical(target,w=>expected[w%2**depth]++);
 const rows=[];
 for(const key of keys){
   let broken=false;for(let d=1;3*d<depth;d++)if(key&(key>>>d)&(key>>>(2*d))&(key>>>(3*d)))broken=true;
   if(broken){
     if(expected[key])throw Error('nonempty broken class');
     rows.push({key,profiles:0,obstructed:true,nodes:0});continue;
   }
   let lo0=0,hi0=0;
   for(let p=0;p<depth;p++)if(key & (1<<p))for(const [l,h,bl,bh] of byThird[p])if((key&l)===l&&!h){lo0|=bl;hi0|=bh;}
   let profiles=0,visited=0,pruned=0,maxDepth=0;
   const levels=Array(34).fill(0);
   function walk(p,lo,hi,bl,bh,k){
     visited++;levels[p-depth]++;maxDepth=Math.max(maxDepth,p);
     if(k===0){
       profiles++;
       if(visitWord)visitWord((lo>>>0)+2**32*(hi>>>0));
       return;
     }
     if(p===width||!fits(p,bl,bh,k)){pruned++;return;}
     walk(p+1,lo,hi,bl,bh,k);
     if(p<32?bl&(1<<p):bh&(1<<(p-32)))return;
     let nl=bl,nh=bh;
     for(const [l,h,b1,b2] of byThird[p])if((lo&l)===l&&(hi&h)===h){nl|=b1;nh|=b2;}
     walk(p+1,p<32?lo|(1<<p):lo,p>=32?hi|(1<<(p-32)):hi,nl,nh,k-1);
   }
   walk(depth,key,0,lo0,hi0,target-pc(key));
   if(profiles!==expected[key])throw Error('incomplete '+key+' '+profiles+' '+expected[key]);
   rows.push({key,profiles,nodes:visited,pruned,max_depth:maxDepth,level_widths:levels});
 }
 return rows;
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const read=path=>readFileSync(new URL(path,import.meta.url));
  const reference=JSON.parse(read('population21-front12.json'));
  const bytes=read('population21-front12.tsv');
  assert.equal(createHash('sha256').update(bytes).digest('hex'),reference.table_sha256);
  const records=bytes.toString('ascii').trim().split('\n').map(line=>line.split('\t').map(Number));
  const first=new Float64Array(4096);
  const checked=(population,each)=>physicalWords(population,w=>{
    const key=w%4096;
    if(!first[key])first[key]=w;
    each(w);
  });
  const result=censusFront(21,JSON.parse(read('maxima-through-45.json')).caps,maskCapacities(20),
    checked,Array.from({length:4096},(_,key)=>key));
  for(const r of result){
    const [key,n,visits,w,obstruction]=records[r.key];
    assert.deepEqual([key,n,visits,w],[r.key,r.profiles,r.nodes,first[r.key]]);
    assert.equal(obstruction>=0,Boolean(r.obstructed));
    if(obstruction>=0){
      const a=obstruction%12,d=Math.floor(obstruction/12);
      assert(d>0 && a+3*d<12 && [0,1,2,3].every(i=>Boolean(key&(1<<(a+i*d)))));
    }
  }
  assert.equal(result.reduce((s,r)=>s+r.nodes,0),reference.total_visited);
  assert.equal(result.reduce((s,r)=>s+r.profiles,0),reference.total_profiles);
  console.log(JSON.stringify({visited:reference.total_visited,profiles:reference.total_profiles,
    possible:reference.possible_initial_words,impossible:reference.impossible_initial_words}));
}
