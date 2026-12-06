'use strict';
// node rank17_optimum16_prefix.js checked_state.json seconds
function newRank17Family(eng, earlier, saved) {
  const prefix=[0,3,18,26,43], initial=[73,96];
  function priceCmp(a,b){return a[0]*b[1]-b[0]*a[1];}
  function sites(r,desired) {
    const k=r.length+1,out=[];
    eng.candidates(eng.signedState(r),r.at(-1)+1,Math.floor((initial[0]*k**3-1)/initial[1]),x=>out.push(x));
    return out.sort((a,b)=>Math.abs(a-desired)-Math.abs(b-desired)||a-b);
  }
  const sixths=sites(prefix,107),roots=[];
  for(const x of sixths)for(const y of sites([...prefix,x],160))roots.push([...prefix,x,y]);
  const excluded=new Map();
  for(const [file,old] of earlier) for(const r of old.records||old.results)
    if((r.visited||0)>0&&priceCmp(r.price,initial)>=0)excluded.set(r.seed.join(','),file);
  const st=saved||{prefix,initial,rootCount:roots.length,sixths,completed:0,nodes:0,
    inherited:[],best:null,price:initial.slice(),improvements:[],complete:false};
  if(st.rootCount!==roots.length||st.sixths.join()!==sixths.join())throw Error('incompatible manifest');
  function step() {
    if(st.completed===roots.length){st.complete=true;return false;}
    const seed=roots[st.completed++];
    if(excluded.has(seed.join(','))){st.inherited.push({seed,file:excluded.get(seed.join(','))});return true;}
    const r=eng.solve(seed,st.price,17);
    st.nodes+=r.nodes;
    if(r.best){st.best=r.best;st.price=r.price;st.improvements.push({seed,price:r.price,row:r.best});}
    return true;
  }
  return {st,step};
}
if(typeof require!=='undefined'&&require.main===module){
  const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
  const read=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
  const eng=vm.runInNewContext(read('signed_deadline_search.js')+'\n({solve,signedState,candidates})');
  const old=['depth17-seven-prefix-neighbors.json','depth17-refined-seven-prefixes.json'].map(n=>[n,JSON.parse(read('receipts/'+n))]);
  const file=process.argv[2],secs=Number(process.argv[3]);if(!file||!Number.isSafeInteger(secs)||secs<1)throw Error('expected checkpoint seconds');
  const job=newRank17Family(eng,old,fs.existsSync(file)?JSON.parse(fs.readFileSync(file,'utf8')):null);
  const start=Date.now();while(Date.now()-start<secs*1000&&job.step()){}
  fs.writeFileSync(file+'.tmp',JSON.stringify(job.st,null,2)+'\n');fs.renameSync(file+'.tmp',file);
  console.log(JSON.stringify([job.st.completed,job.st.rootCount,job.st.nodes,job.st.price]));
}
