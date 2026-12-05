'use strict';

function rank17FourWorker(search, existing) {
  const prefix = [0,3,8,26];
  const cutoff = [73,96];
  const original = [0,3,8,26,43,107,161,272,517,550,997,1314,1645,2010,2219,3054,3718];
  function threeSums(row) {
    const seen = new Set();
    for (let i=0; i<row.length; i++) {
      for (let j=i; j<row.length; j++) {
        for (let k=j; k<row.length; k++) {
          const sum=row[i]+row[j]+row[k];
          if (seen.has(sum)) return null;
          seen.add(sum);
        }
      }
    }
    return seen;
  }
  function cost(row) {
    let p=0,q=1;
    for (let i=0; i<row.length; i++) {
      const cube=(i+1)**3;
      if (row[i]*q>p*cube) [p,q]=[row[i],cube];
    }
    let a=p,b=q;
    while (b) [a,b]=[b,a%b];
    return [p/a,q/a];
  }
  function admissible(row, target) {
    const rank = row.length+1, cap = Math.floor((cutoff[0]*rank**3-1)/cutoff[1]);
    const values=[];
    for (let x=row.at(-1)+1; x<=cap; x++) if (threeSums([...row,x])) values.push(x);
    return values.sort((a,b)=>Math.abs(a-target)-Math.abs(b-target)||a-b);
  }
  const fifths = admissible(prefix,38);
  const state = existing || {
    prefix, initial: cutoff, fifths, cursor:[0,0,0], visited_new:0, completed_seventh_new:0,
    best:{price:cutoff,row:original}, completed_fifths:[], completed_sixths:[],
    inherited_branch:{fifth:43,source:'13b11580da9e98b8fca831013d5ea509e50dec8b',
      receipt:'receipts/depth17-five-prefix-0382643.json',visits:107048265,closed_below:cutoff},
    complete:false
  };
  if (state.prefix.join()!==prefix.join() || state.fifths.join()!==fifths.join())
    throw Error('checkpoint prefix or order differs');
  const cache=new Map();
  function children(row,target) {
    const key=row.join();
    if (!cache.has(key)) cache.set(key,admissible(row,target));
    return cache.get(key);
  }
  function step() {
    if (state.complete) return false;
    let [i,j,k]=state.cursor;
    if (i===fifths.length) {state.complete=true; return false;}
    const fifth=fifths[i];
    if (fifth===43) {
      state.completed_fifths.push({fifth, inherited:true});
      state.cursor=[i+1,0,0]; return true;
    }
    const frow=[...prefix,fifth], sixths=children(frow,107);
    if (j===sixths.length) {
      state.completed_fifths.push({fifth,sixths:sixths.length});
      state.cursor=[i+1,0,0]; return true;
    }
    const sixth=sixths[j], srow=[...frow,sixth], sevenths=children(srow,161);
    if (k===sevenths.length) {
      state.completed_sixths.push({fifth,sixth,sevenths:sevenths.length,
        total_new_nodes:state.visited_new});
      state.cursor=[i,j+1,0]; return true;
    }
    const seed=[...srow,sevenths[k]], [p,q]=state.best.price;
    const out=search(seed,p,q);
    if (out.best) {
      const checked=threeSums(out.best), price=cost(out.best);
      if (!checked || checked.size!==969 || price.join()!==out.best_price.join() ||
          price[0]*q>=p*price[1]) throw Error('invalid improved row');
      state.best={price,row:out.best,distinct_triples:checked.size};
    }
    state.visited_new+=out.visited;
    state.completed_seventh_new++;
    state.cursor=[i,j,k+1];
    return true;
  }
  return {state,step};
}

if (typeof require!=='undefined' && require.main===module) {
  const fs=require('node:fs');
  const path=require('node:path');
  const vm=require('node:vm');
  const search=vm.runInNewContext(fs.readFileSync(path.join(__dirname,'depth17_prefix_search.js'),'utf8')+'\nrank17PrefixSearch');
  const target=process.argv[2], limit=Number(process.argv[3] || 600);
  if (!target || !Number.isSafeInteger(limit) || limit<1) throw Error('usage: node depth17_four_driver.js checkpoint.json seconds');
  const existing=fs.existsSync(target)?JSON.parse(fs.readFileSync(target,'utf8')):null;
  const job=rank17FourWorker(search,existing), start=Date.now();
  while (Date.now()-start<limit*1000 && job.step()) {}
  fs.writeFileSync(target+'.tmp',JSON.stringify(job.state,null,2)+'\n');
  fs.renameSync(target+'.tmp',target);
  console.log(JSON.stringify({cursor:job.state.cursor,best:job.state.best.price,complete:job.state.complete}));
}
