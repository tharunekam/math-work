'use strict';
function renderProjection(idx,word,packet,result){
 const list=(a,f=String)=>'['+a.map(f).join(',')+']',key='p'+String(idx).padStart(4,'0'),bays=packet.cells.filter(c=>c.isBay);
 const packed=Array.from(word).reduce((n,h,i)=>n+(BigInt(h)<<BigInt(3*i)),0n);
 const cores=result.boxes.map(b=>b.xy);
 const spec='⟨'+packed+','+(packet.inputs.length+1)+','+packet.den+',\n  '+list(bays,c=>'⟨'+c.lo+','+c.hi+','+list(c.exclusions)+'⟩')+',\n  '+list(cores,q=>list(q,([x,y])=>'('+x+','+y+')'))+'⟩';
 return 'import GramProjectionCore\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Erdos132.GramProjection.Cases\nopen Erdos132.GramProjection\n\ndef '+key+' : Packet :=\n  '+spec+'\n\ntheorem '+key+'_valid : valid '+key+' = true := by decide\nend Erdos132.GramProjection.Cases\n#print axioms Erdos132.GramProjection.Cases.'+key+'_valid\n';}
module.exports=renderProjection;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
 const roots=require('./seven-real-root-corridors.js'),{arrange,replayRootPacket}=require('./render-root-corridor-packets.js'),project=require('./project-certified-seven-root-bays.js'),shard=Number(process.argv[2]),dir=process.argv[3],count=Number(process.argv[4]||16);
 if(!dir||!Number.isInteger(shard)||shard<0||shard>=count)throw Error('bad shard');fs.mkdirSync(dir,{recursive:true});
 const words=new Map(read('seven-five-labelled-patterns.json').patterns.map(r=>[r.idx,r.word])),rows=[...read('seven-lower-model-cover.json').map(r=>({idx:r.sourceIndex,word:r.word,eliminants:r.eliminants})),...Array.from({length:8},(_,k)=>read('seven-rigid-gram-cover-'+k+'.json')).flat().map(r=>({idx:r.idx,word:words.get(r.idx),eliminants:r.eliminants}))].sort((a,b)=>a.idx-b.idx);
 if(rows.length!==389)throw Error('missing systems');const manifest=[];
 for(const r of rows.filter((w,i)=>i%count===shard)){const t=arrange(r.eliminants,roots(r.eliminants));replayRootPacket(t);const data=project(r.word,t);
  const name='GramProjectionWord'+String(r.idx).padStart(4,'0'),src=renderProjection(r.idx,r.word,t,data);fs.writeFileSync(path.join(dir,name+'.lean'),src);fs.writeFileSync(path.join(dir,name+'.json'),JSON.stringify({idx:r.idx,word:r.word,den:t.den,bays:t.cells.filter(c=>c.isBay),...data})+'\n');
  manifest.push({idx:r.idx,...data.reasons,sourceBytes:Buffer.byteLength(src)});}
 fs.writeFileSync(path.join(dir,'trace-manifest.json'),JSON.stringify(manifest)+'\n');console.log(JSON.stringify(manifest));}
