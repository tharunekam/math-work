'use strict';
// node depth19_seven_driver.js receipt.json seconds
function sevenDriver(eng, saved) {
  const prefix=[0,3,18,26,43,107,161], initial=[3181,3375];
  function children(seed,near) {
    const out=[], i=seed.length+1;
    eng.candidates(eng.signedState(seed),seed.at(-1)+1,Math.floor((initial[0]*i**3-1)/initial[1]),x=>out.push(x));
    return out.sort((a,b)=>Math.abs(a-near)-Math.abs(b-near)||a-b);
  }
  const eighth=children(prefix,263), start=[0,3,18,26,43,107,161,263,653,904,995,1586,2022,2378,3181,3578,4419,5048,6202];
  const st=saved||{prefix,initial,eighth,cursor:[0,0],best:start,price:initial.slice(),nodes:0,completedNinth:0,
    closedEighth:[],improvements:[],complete:false,inherited:'4ca8f701e50a9c28d83adb1e29f6a015bee60673'};
  const cache=new Map();
  function step() {
    if(st.complete)return false;
    const [i,j]=st.cursor;
    if(i===eighth.length){st.complete=true;return false;}
    const x=eighth[i];
    if(x===263){st.closedEighth.push({x,inherited:true});st.cursor=[i+1,0];return true;}
    const eight=[...prefix,x];if(!cache.has(x))cache.set(x,children(eight,653));
    const ninth=cache.get(x);
    if(j===ninth.length){st.closedEighth.push({x,ninthSites:ninth.length,nodesCumulative:st.nodes});
      st.cursor=[i+1,0];return true;}
    const y=ninth[j],r=eng.solve([...eight,y],st.price,19);
    if(r.best){st.best=r.best;st.price=r.price;st.improvements.push({eighth:x,ninth:y,price:r.price,row:r.best});}
    st.nodes+=r.nodes;st.completedNinth++;st.cursor=[i,j+1];return true;
  }
  return {st,step};
}
if(typeof require!=='undefined'&&require.main===module){
  const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
  const eng=vm.runInNewContext(fs.readFileSync(path.join(__dirname,'signed_deadline_search.js'),'utf8')+'\n({solve,signedState,candidates})');
  const [receipt,ss]=process.argv.slice(2),seconds=Number(ss);
  if(!receipt||!Number.isSafeInteger(seconds)||seconds<1)throw Error('expected receipt.json seconds');
  const driver=sevenDriver(eng,fs.existsSync(receipt)?JSON.parse(fs.readFileSync(receipt,'utf8')):null),t=Date.now();
  while(Date.now()-t<seconds*1000&&driver.step()){}
  fs.writeFileSync(receipt+'.tmp',JSON.stringify(driver.st,null,2)+'\n');fs.renameSync(receipt+'.tmp',receipt);
  console.log(JSON.stringify([driver.st.cursor,driver.st.price,driver.st.nodes,driver.st.complete]));
}
