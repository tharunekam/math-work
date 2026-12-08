function jointMatching(m,edges,limit){
 let state=m,rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296};let best=[],score=0;
 const ts=[...new Set(edges.map(e=>e[3]))];for(let attempt=0;attempt<limit;attempt++){
 let chosen=[],counts=[0,0],takenP=new Set,takenS=new Set;const gs=ts.map(t=>{let es=edges.filter(e=>e[3]===t);return {es,key:Math.log(es.length+0.3)*rand()+2*rand()}}).sort((a,b)=>a.key-b.key);
 for(const {es}of gs){let options=es.filter(e=>!takenP.has(e[1])&&!takenS.has(e[2]));let low=counts[0]<counts[1]?0:counts[1]<counts[0]?1:-1;if(low!==-1&&rand()<0.92&&options.some(e=>e[0]===low))options=options.filter(e=>e[0]===low);if(!options.length)continue;
 let e=options[Math.floor(rand()*options.length)];chosen.push(e);takenP.add(e[1]);takenS.add(e[2]);counts[e[0]]++}
 let got=Math.min(...counts);if(got>score||got===score&&chosen.length>best.length){score=got;best=chosen}if(score>=Math.min(12,Math.floor(ts.length/2)))break}
 return [score,best]}
module.exports={jointMatching};
