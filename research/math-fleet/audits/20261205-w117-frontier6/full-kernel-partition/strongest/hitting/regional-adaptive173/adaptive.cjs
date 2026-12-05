'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib');
const [formula,roster,planFile,partArg,widthArg,output]=process.argv.slice(2);
const out=path.resolve(output);fs.mkdirSync(out,{recursive:true});const H=b=>crypto.createHash('sha256').update(b).digest('hex');
const input=fs.readFileSync(formula),rr=fs.readFileSync(roster),data=JSON.parse(fs.readFileSync(planFile)),part=Number(partArg),width=Number(widthArg);
if(H(input)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||H(rr)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'||data.length!==173||new Set(data.map(r=>r.id)).size!==173||width!==16||part<0||part>=16)throw Error('input scope');
const guards=JSON.parse(rr),db=input.toString().trim().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));
const run=require('../regional-new-1201-1203-1204/original_ap_search.cjs')(input.toString());
const checkerFile=path.join(__dirname,'../regional-first-four/check.cjs'),checker=fs.readFileSync(checkerFile),git=buf=>crypto.createHash('sha1').update('blob '+buf.length+'\0').update(buf).digest('hex');
if(git(checker)!=='6ec32bb581badc60b4a1dda38372facb1959c738')throw Error('checker identity');
const cs=checker.toString();const verify=Function('return ('+cs.slice(cs.indexOf('function independentOriginal('),cs.indexOf('const [formula,roster,id,file]')).trim()+')')()(db);
function cover(c){if(JSON.stringify(guards[c.id])!==JSON.stringify(c.guard)||c.alternatives.some(x=>!db[c.source_AP_row-1].includes(x)))throw Error('scope');
 const [row,hs]=c.source_RUP,values=new Set(row.map(x=>-x));if(!row.every(x=>c.guard.includes(-x)||c.alternatives.includes(x)))throw Error('cover clause');
 for(const [k,h]of hs.entries()){if(h<1||h>21602)throw Error('positive original hint');const r=db[h-1];if(r.some(x=>values.has(x)))throw Error('satisfied hint');const f=r.filter(x=>!values.has(-x));if(!f.length){if(k+1!==hs.length)throw Error('early conflict');return}if(f.length!==1)throw Error('nonunit hint');values.add(f[0]);}throw Error('missing root contradiction')}
const overall=[];const chosen=data.filter((_,k)=>k%width===part);
for(const c of chosen){
 cover(c);const done=[],checks=[],remaining=new Set(c.alternatives);let total=0;
 function save(){const m={id:c.id,guard:c.guard,true_blue:done.map(x=>-x),original_cover:c.source_RUP,chosen_AP:c.source_AP_row,source_alternatives:c.alternatives,remaining:[...remaining],complete:remaining.size===0,checks,total_nodes:total,canonical_roster_sha256:H(rr),original_sha256:H(input)};fs.writeFileSync(path.join(out,c.id+'.json'),JSON.stringify(m,null,2)+'\n');return m;}
 function attempt(v,cap,pass){
  const extra=[...done.map(x=>-x),v],g=[...c.guard,...extra],r=run(g,cap,'lookahead');const m={literal:v,extra,pass,result:r.kind,visited:r.nodes,ms:r.ms,cap};
  if(r.kind==='UNSAT'){const bytes=Buffer.alloc(2*r.nodes);for(let j=0;j<r.nodes;j++)bytes.writeUInt16LE(r.tape[j],2*j);m.replay=verify(bytes,g);if(m.replay.nodes!==r.nodes)throw Error('wrong check count');m.sha256=H(bytes);m.file=c.id+'-'+v+'.u16.gz';const gz=zlib.gzipSync(bytes,{level:6});m.compressed_sha256=H(gz);fs.writeFileSync(path.join(out,m.file),gz);done.push(v);remaining.delete(v);}
  else if(r.kind==='SAT'){if(!db.every(row=>row.some(x=>r.model.includes(Math.abs(x))===(x>0))))throw Error('model');m.model=r.model;}
  else if(r.kind==='partial')m.frontier=r.partial.slice(0,6);else throw Error('unexpected init status');
  total+=r.nodes;checks.push(m);save();return m;
 }
 for(const v of c.alternatives){const m=attempt(v,c.alternatives.length<=4?75000:32000,1);if(m.result==='SAT')throw Error('actual original counterexample case '+c.id)}
 if(done.length){for(const v of [...remaining]){if(total>=1150000)break;const m=attempt(v,Math.min(180000,1150000-total),2);if(m.result==='SAT')throw Error('actual original counterexample case '+c.id)}}
 const m=save();overall.push({id:c.id,closed:m.complete,proved_blues:m.true_blue,nodes:m.total_nodes});fs.writeFileSync(path.join(out,'index.json'),JSON.stringify({part,ids:chosen.map(x=>x.id),results:overall},null,2)+'\n');console.log('Canonical',c.id,'closed',m.complete,'blue',m.true_blue.length,'of',c.alternatives.length);
}
