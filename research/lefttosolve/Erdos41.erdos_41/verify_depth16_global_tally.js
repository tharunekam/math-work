'use strict';
// node verify_depth16_global_tally.js at the recorded math-work revision.
function verifyDepth16(read,hash) {
  function assert(ok,reason){if(!ok)throw Error(reason);}
  function triples(a){const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
    const x=a[i]+a[j]+a[k];if(s.has(x))return null;s.add(x);
  }return s;}
  function rational(x){return Array.isArray(x)?x:x.split('/').map(Number);}
  function cmp(a,b){return a[0]*b[1]-b[0]*a[1];}
  function cost(a){let c=[0,1];for(let i=0;i<a.length;i++){const d=[a[i],(i+1)**3];if(cmp(d,c)>0)c=d;}return c;}
  function rowOK(row){return row.length===16&&row[0]===0&&row.every((v,i)=>Number.isSafeInteger(v)&&(!i||v>row[i-1]))&&triples(row)?.size===816;}
  const conf=JSON.parse(read('Depth16OptimizeRequest.json')), price=rational(conf.threshold);
  for(const [path,expected] of Object.entries(conf.sources))assert(hash(read(path))===expected,'source '+path);
  const generated=read('depth15_seed.cpp').replace('constexpr int length = 15;','constexpr int length = 16;')
    .replace('constexpr int maximum_value = 2800;','constexpr int maximum_value = 3000;');
  assert(hash(generated)===conf.generated_cpp_sha256,'generated C++');
  assert(rowOK(conf.incumbent)&&cmp(cost(conf.incumbent),price)===0,'incumbent');
  let all=[[0]];
  for(let i=2;i<=5;i++){
    const cap=Math.floor((price[0]*i**3-1)/price[1]),next=[];
    for(const seed of all)for(let x=seed.at(-1)+1;x<=cap;x++){
      const r=[...seed,x];if(triples(r))next.push(r);
    }
    all=next;
  }
  assert(all.length===conf.all_five_prefixes,'total seed count');
  const ordered=all.map((_,i)=>all[i*conf.stride%all.length]);
  assert(new Set(ordered.map(s=>s.join(','))).size===all.length,'stride is permutation');
  assert(hash(ordered.flat())===conf.all_pool_sha256,'all pool hash');
  const reused=new Set(),reuseAudit={};
  for(const [name,expected] of Object.entries(conf.previous_searches)){
    const raw=read('receipts/'+name);assert(hash(raw)===expected,'receipt hash '+name);
    const a=JSON.parse(raw), records=a.records||a.seeds;
    const bound=rational(a.bound||a.price||a.strict_incumbent);
    const row=a.row||a.final_row||a.final_incumbent;
    assert(rowOK(row)&&cmp(cost(row),bound)===0&&cmp(bound,price)>=0,'prior bound '+name);
    for(const rr of records){const seed=rr.seed||rr.prefix;
      assert(seed.length===5&&(rr.visits||rr.visited)>0,'reused search record');reused.add(seed.join(','));}
    reuseAudit[name]={sha256:expected,records:records.length};
  }
  const remaining=ordered.filter(s=>!reused.has(s.join(',')));
  assert(remaining.length===conf.remaining&&hash(remaining.flat())===conf.remaining_pool_sha256,'remaining pool');
  let next=0,nodes=0;const shards=[];
  for(let i=0;i<4;i++){
    const file='receipts/depth16-global-395-576-shard-'+i+'.json',raw=read(file),s=JSON.parse(raw);
    assert(s.epoch===conf.epoch&&s.pool_sha256===conf.remaining_pool_sha256,'shard identity');
    assert(s.range[0]===next&&s.range[0]===Math.floor(i*remaining.length/4)&&s.range[1]===Math.floor((i+1)*remaining.length/4),'partition');
    assert(s.range.join(',')===conf.ranges[i].join(','),'configured shard');
    assert(s.complete&&s.next_seed===s.range[1]&&s.nodes>=s.range[1]-s.range[0],'complete shard');
    assert(rowOK(s.best_row)&&cmp(cost(s.best_row),rational(s.best_price))===0&&cmp(rational(s.best_price),price)===0,'shard upper');
    shards.push({file,sourceSha256:hash(raw),range:s.range,searchNodes:s.nodes,bestPrice:s.best_price,producer:s.producer||s.workflow});
    next=s.next_seed;nodes+=s.nodes;
  }
  assert(next===remaining.length,'terminal cursor');
  const tight=conf.incumbent.flatMap((x,i)=>x*price[1]===price[0]*(i+1)**3?[i+1]:[]);
  return {epoch:conf.epoch,unrestrictedPrice:conf.threshold,witness:conf.incumbent,tightRanks:tight,distinctTripleSums:816,
    totalFivePrefixes:all.length,reusedFivePrefixes:all.length-remaining.length,newFivePrefixes:remaining.length,
    poolSha256:conf.all_pool_sha256,newPoolSha256:conf.remaining_pool_sha256,newNodes:nodes,sources:conf.sources,
    generatedCppSha256:conf.generated_cpp_sha256,reusedReceipts:reuseAudit,shards};
}
if(typeof require!=='undefined'&&require.main===module){const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
  const read=n=>fs.readFileSync(path.join(__dirname,n),'utf8'),hash=x=>crypto.createHash('sha256').update(typeof x==='string'?x:Buffer.from(x)).digest('hex');
  console.log(JSON.stringify(verifyDepth16(read,hash),null,2));
}
