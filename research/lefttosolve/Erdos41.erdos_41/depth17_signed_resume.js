'use strict';
// node depth17_signed_resume.js checkpoint.json seconds
function signedRank17Adapter(solve) {
  return function (seed,p,q) {
    const r=solve(seed,[p,q],17);
    let [n,d]=r.price,a=n,b=d;
    while(b){const z=a%b;a=b;b=z;}
    return {best:r.best,best_price:[n/a,d/a],visited:r.nodes};
  };
}
if(typeof require!=='undefined' && require.main===module) {
  const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
  const read=(name)=>fs.readFileSync(path.join(__dirname,name),'utf8');
  const core=vm.runInNewContext(read('signed_deadline_search.js')+'\nsolve');
  const driver=vm.runInNewContext(read('depth17_four_driver.js')+'\nrank17FourWorker');
  const file=process.argv[2],seconds=Number(process.argv[3] || 600);
  if(!file || !Number.isSafeInteger(seconds) || seconds<=0)throw Error('expected checkpoint.json seconds');
  const state=JSON.parse(fs.readFileSync(file,'utf8'));
  const runner=driver(signedRank17Adapter(core),state),started=Date.now();
  while(Date.now()-started<seconds*1000 && runner.step()) {}
  fs.writeFileSync(file+'.tmp',JSON.stringify(runner.state,null,2)+'\n');
  fs.renameSync(file+'.tmp',file);
  console.log(JSON.stringify({cursor:runner.state.cursor,visited:runner.state.visited_new,complete:runner.state.complete}));
}
