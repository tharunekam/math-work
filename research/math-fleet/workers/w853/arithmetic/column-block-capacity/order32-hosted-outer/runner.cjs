"use strict";
const fs=require("node:fs"),path=require("node:path"),os=require("node:os"),crypto=require("node:crypto"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const id=b=>crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
const config=require("./cases.json"),pins=require("./input-pins.json"),gzip=require("./deterministic-gzip"),{makeEngine}=require("./engine");
function atomic(file,data){const tmp=file+".tmp";fs.writeFileSync(tmp,data);fs.renameSync(tmp,file);}
function json(file,obj){atomic(file,JSON.stringify(obj)+"\n");}
function read(file){return JSON.parse(fs.readFileSync(file,"utf8"));}
function inputs(){for(const [file,sha]of Object.entries(pins)){const b=fs.readFileSync(path.join(__dirname,file));assert.equal(id(b),sha,"input identity "+file);}}
function create(spec){return makeEngine(require("./stock-inputs.json"),fs.readFileSync(path.join(__dirname,"four-block-fast.js"),"utf8"),require("./loader"),require("./budget-gibbs"),require("./energy-score"),require("./low-counter").lowCounter,{swap12:require("./bank-swap12.json"),swap23:require("./bank-swap23.json"),cycle:require("./bank-cycle.json")},spec.banks);}
function run(mode,spec,dir,seconds){
 assert(mode==="make"||mode==="replay");assert(Number.isSafeInteger(seconds)&&seconds>0);inputs();const make=mode==="make",eng=create(spec),deadline=Date.now()+1000*seconds;
 assert.equal(String(eng.low(spec.prefix)),spec.low);assert(spec.prefix.some((d,i)=>d!==i+1));
 if(make)fs.mkdirSync(dir,{recursive:true});else assert(fs.existsSync(dir),"missing output directory");
 const declaration={schema:1,n:32,case:spec,sourcePins:pins};const header=path.join(dir,"case.json");if(fs.existsSync(header))assert.deepEqual(read(header),declaration);else{assert(make);json(header,declaration);}
 const queue=[spec.prefix],blocked=[],unavailable=[],seen=new Set(),done=[];let head=0,leaves=0,references=0,terminal=0,supplementary=0;
 function summary(){const pending=queue.slice(head).concat(unavailable),allOpen=pending.concat(blocked);const lowOpen=allOpen.reduce((s,p)=>s+eng.low(p),0n),total=eng.factorial(31-spec.prefix.length);
  return {schema:1,n:32,key:spec.key,fixedPrefix:spec.prefix,status:allOpen.length?"partial":"strict",ordinaryPackets:done.length,leaves,references,terminal,supplementary,all:String(total),strict:String(total-lowOpen),identity:"0",low:spec.low,lowOpen:String(lowOpen),pending,unresolvedWords:blocked,packets:done};}
 while(head<queue.length&&Date.now()<deadline){const p=queue[head],key=p.join("-");assert(!seen.has(key),"duplicate queue prefix");seen.add(key);const rawName="row-"+key+".b64",recName="receipt-"+key+".json",auxName="resolution-"+key+".json",rawPath=path.join(dir,rawName),recPath=path.join(dir,recName),auxPath=path.join(dir,auxName);
  if(!make&&(!fs.existsSync(rawPath)||!fs.existsSync(recPath)||!fs.existsSync(auxPath))){unavailable.push(p);head++;continue;}
  let z,raw;if(fs.existsSync(rawPath)){raw=fs.readFileSync(rawPath);z=JSON.parse(zlib.gunzipSync(Buffer.from(raw.toString("ascii").trim(),"base64")));}
  else{z=eng.propose(p,spec.budget);raw=Buffer.from(gzip.base64(gzip.encode(JSON.stringify(z)+"\n"))+"\n","ascii");atomic(rawPath,raw);}
  const ar=id(raw),r=eng.priced(z,p),verified=eng.inspect(z,r,ar,spec.budget),aux={children:verified.children,unresolved:verified.unresolved,supplements:verified.supplements};
  if(make){json(recPath,verified.receipt);json(auxPath,aux);}else{assert.deepEqual(read(recPath),verified.receipt);assert.deepEqual(read(auxPath),aux);}
  const fullOpen=z.p.open.reduce((s,w)=>s+eng.factorial(31-w.length),0n);assert.equal(String(fullOpen),r.open);
  const pin={prefix:p,archive:ar,file:rawName,receipt:id(fs.readFileSync(recPath)),receiptFile:recName,resolution:id(fs.readFileSync(auxPath)),resolutionFile:auxName};
  done.push(pin);queue.push(...verified.children);blocked.push(...verified.unresolved);leaves+=r.leaves;references+=r.references;terminal+=z.p.open.filter(x=>x.length===31).length;supplementary+=aux.supplements.length;head++;
  if(make){json(path.join(dir,"progress.json"),summary());console.log(JSON.stringify({prefix:p,original:pin.receipt,openChildren:aux.children.length,unresolved:aux.unresolved.length}));}
 }
 const answer=summary(),file=path.join(dir,make?"summary.json":"replay.json");if(!make&&fs.existsSync(path.join(dir,"summary.json"))){const expected=read(path.join(dir,"summary.json"));if(answer.status==="strict"||expected.status==="strict")assert.deepEqual(answer,expected);}
 json(file,answer);if(!make)console.log(JSON.stringify({key:answer.key,status:answer.status,ordinaryPackets:answer.ordinaryPackets,lowOpen:answer.lowOpen,receipt:id(fs.readFileSync(file))}));return answer;
}
function main(){const [mode,key,output,limit]=process.argv.slice(2);if(mode==="selftest"){const dir=fs.mkdtempSync(path.join(os.tmpdir(),"w853-outer32-"));try{const s=config.control,a=run("make",s,dir,300),b=run("replay",s,dir,300);assert.deepEqual(a,b);assert.equal(a.status,"strict");assert.equal(a.packets[0].archive,config.controlArchive);assert.equal(config.cases.length,8);assert.equal(new Set(config.cases.map(x=>x.key)).size,8);console.log("stock control and deterministic archive verified");}finally{fs.rmSync(dir,{recursive:true,force:true});}return;}
 const spec=config.cases.find(x=>x.key===key);assert(spec,"unknown reserved case");
 if(mode==="gate"){const a=read(path.join(output,"summary.json")),b=read(path.join(output,"replay.json"));assert.deepEqual(a,b);assert.equal(a.key,key);assert.equal(a.status,"strict");console.log("strict verified: "+key);return;}
 assert(output,"output directory required");run(mode,spec,path.resolve(output),limit===undefined?14400:Number(limit));}
module.exports={run,main};if(require.main===module)main();
