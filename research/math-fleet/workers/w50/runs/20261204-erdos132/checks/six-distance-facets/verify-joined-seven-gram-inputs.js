'use strict';
/* Rebuild each signed certificate and compare its exact integer coefficient
   arrays with the independently frozen root- and coordinate-case inputs. */
function checkJoin(rows,gram,build,replay,render) {
  if(rows.length!==389 || new Set(rows.map(r=>r.idx)).size!==389)throw Error('incomplete isolated bank');
  return rows.map(r=>{
    const t=build(r.word,7,gram);
    replay(t);
    if(JSON.stringify(t.eliminants)!==JSON.stringify(r.eliminants))throw Error('coefficient discrepancy at '+r.idx);
    const colors=Array.from(t.word,Number),k=t.eliminants.length+1;
    if(t.N!==7||colors.length!==21||colors[0]!==0||Math.min(...colors)<0||Math.max(...colors)+1!==k)
      throw Error('palette discrepancy at '+r.idx);
    return {idx:r.idx,k,goals:t.eliminants.length,positiveRows:t.rows.length,joinedBytes:render(r.idx).length};
  });
}
module.exports=checkJoin;
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
  const tag=new Map(read('seven-five-labelled-patterns.json').patterns.map(r=>[r.idx,r.word]));
  const rows=[...read('seven-lower-model-cover.json').map(r=>({idx:r.sourceIndex,word:r.word,eliminants:r.eliminants})),
    ...Array.from({length:8},(_,i)=>read('seven-rigid-gram-cover-'+i+'.json')).flat().map(r=>({idx:r.idx,word:tag.get(r.idx),eliminants:r.eliminants}))].sort((a,b)=>a.idx-b.idx);
  const out=checkJoin(rows,require('./seven-rigid-gram-eliminants.js'),require('./make-seven-positive-gram-trace.js'),
    require('./render-positive-gram-packets.js').replayTrace,require('./render-joined-physical-gram-words.js'));
  const expected=read('joined-seven-gram-input-receipt.json');
  if(JSON.stringify(out)!==JSON.stringify(expected))throw Error('receipt discrepancy');
  console.log(JSON.stringify({words:out.length,goals:out.reduce((n,r)=>n+r.goals,0),rows:out.reduce((n,r)=>n+r.positiveRows,0)}));
}
