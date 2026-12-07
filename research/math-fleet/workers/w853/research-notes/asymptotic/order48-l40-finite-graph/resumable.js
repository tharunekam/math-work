function resumable(original,bank){
 const needle=bank?"new Function('module',b)(m)":"new Function('module',t)(m)",arg=bank?'b':'t';
 const rewrite=`function chunk(source){
 const change=(a,b)=>{if(source.split(a).length!==2)throw Error('resumable graph hook '+a);source=source.replace(a,b);};
 change('function close(words){','function close(words,previous=null,budget=Infinity){');
 change('let live=words.map((_,i)=>i),planes=[],minimum=null;','let live=previous?previous.live:words.map((_,i)=>i),planes=previous?previous.planes:[],minimum=previous?previous.minimum:null;const stop=planes.length+budget;');
 change('while(live.length){const first=live[0];','while(live.length&&planes.length<stop){const first=live[0];');
 change('return {covered:true,leaves:words.length,minimum,planes};','return live.length?{pending:true,live,planes,minimum}:{covered:true,leaves:words.length,minimum,planes};');
 return source;
 }`;
 if(original.split(needle).length!==2)throw Error('resumable wrapper');
 return original.replace(needle,rewrite+";new Function('module',chunk("+arg+"))(m)");
}
async function runChunks(I,z,L,words,rawSource,fast,start,template,checkpoint,original,bank){
 const mod=s=>new Function('module','require',s+';return module.exports')({},{main:null}),G=mod(resumable(rawSource,bank)).instantiate(mod(z.source).open(z.raw),{...z.raw,fastBlock:fast},z.inputs,L);
 let state=start,previous=checkpoint;while(!state||state.pending){state=G.close(words,state,36);const t=await I.write({'previous':I.T(previous),'progress.json':JSON.stringify(state)+'\n'});previous=t;notify([L,state.pending?'checkpoint':state.covered?'complete':'open',state.planes.length,state.live?.length||state.unresolved||0,t,state.minimum]);if(!state.pending)break;}
 if(!state.covered)return null;
 const tpl=await I.list(template),mode=bank?'38':'36';let cli=(await I.blob(tpl['run.js'].sha)).replaceAll('34',mode);
 const source=resumable(rawSource,bank),em=await I.list(original),sm=await I.list(em.setup.sha);let extra={};if(bank){const bm=await I.list(sm.bank.sha);extra={'anchors.json':bm['anchors.json'],'extra-planes.json':bm['extra-planes.json']};cli=cli.replace('55000','80000').replace('const out=G.search(scalar,planes,',"const extra=G.cachedBank(require('./anchors.json'));assert.deepEqual(extra,require('./extra-planes.json'));const out=G.search(scalar,[...planes,...extra],");}
 const final=await I.write({...tpl,...extra,'graph.js':source,'scalar.json':sm['scalar.json'],'terminal.json':em['terminal.json']||em['enumeration.json'],'closure.json':JSON.stringify(state)+'\n','run.js':cli,intermediate:I.T(previous)});
 return final;
}