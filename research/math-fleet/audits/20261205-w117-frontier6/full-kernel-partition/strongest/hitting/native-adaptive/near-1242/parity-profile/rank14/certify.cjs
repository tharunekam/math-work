#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),zlib=require('node:zlib'),path=require('node:path'),crypto=require('node:crypto');
const {spawnSync}=require('node:child_process');
const [mode,baseDir,actualFormula,rosterFile,exe,output,...extra]=process.argv.slice(2);
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const formulaBytes=fs.readFileSync(actualFormula),rosterBytes=fs.readFileSync(rosterFile);
if(sha(formulaBytes)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||sha(rosterBytes)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('wrong canonical input');
const formula=formulaBytes.toString().trimEnd().split('\n').slice(1).map(line=>line.trim().split(/\s+/).slice(0,-1).map(Number));
const guard=JSON.parse(rosterBytes)[1242];
const watched=function watched(rows){const n=278,w=Array.from({length:557},()=>[]),a=new Int16Array(rows.length),b=new Int16Array(rows.length),sing=[];for(let i=0;i<rows.length;i++){if(rows[i].length===1){sing.push(i);continue}a[i]=0;b[i]=1;w[n+rows[i][0]].push(i);w[n+rows[i][1]].push(i)}return function test(guard,hints=false){const st=new Int8Array(279),q=[],proof=[];let conflict=false;function set(l,id){const v=Math.abs(l),sign=Math.sign(l);if(st[v]===sign)return true;if(hints&&id>0)proof.push(id);if(st[v]===-sign){conflict=true;return false}st[v]=sign;q.push(l);return true}for(const l of guard)if(!set(l,0))break;for(const i of sing)if(!conflict&&!set(rows[i][0],i+1))break;for(let h=0;h<q.length&&!conflict;h++){const f=-q[h],list=w[n+f];for(let j=0;j<list.length;){const i=list[j],r=rows[i],swap=r[b[i]]===f,other=swap?a[i]:b[i],l=r[other];if(st[Math.abs(l)]*Math.sign(l)===1){j++;continue}let k=0;while(k<r.length&&(k===other||st[Math.abs(r[k])]*Math.sign(r[k])===-1))k++;if(k<r.length){if(swap)b[i]=k;else a[i]=k;w[n+r[k]].push(i);list[j]=list[list.length-1];list.pop();continue}if(!set(l,i+1))break;j++}}return{st,q,conflict,proof}}};
function independentOriginal(formula){const n=278,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}

const propagate=watched(formula),verify=independentOriginal(formula),search=require(path.resolve(baseDir,'quick-original.cjs'))(formula);
const seen13=JSON.parse(fs.readFileSync(path.join(baseDir,'../profiles-13.json')));
if(seen13.length!==1401)throw Error('prior positive proof scope');
const priorHash=sha(fs.readFileSync(path.join(baseDir,'../profiles-13.json')));
if(priorHash!=='15534d2f3aa0ee3ad04fed896e14eb0d0e0a7fa75bd41c7de719bd12bc2efcc3')throw Error('prior subset catalogue');
const smaller=new Map(seen13.map((v,i)=>[v.join(','),i]));
function requireThat(test,label){if(!test)throw Error(label)}
function verifyHints(g,hints){
  const st=new Int8Array(279);
  for(const l of g){const x=Math.abs(l);requireThat(st[x]!==-Math.sign(l),'inconsistent guard');st[x]=Math.sign(l)}
  for(let i=0;i<hints.length;i++){
    const c=formula[hints[i]-1],unset=c.filter(l=>!st[Math.abs(l)]);
    requireThat(!c.some(l=>st[Math.abs(l)]===Math.sign(l)),'satisfied hint');
    if(unset.length===0){requireThat(i+1===hints.length,'trailing hints');return}
    requireThat(unset.length===1,'nonunit hint');st[Math.abs(unset[0])]=Math.sign(unset[0]);
  }
  throw Error('missing conflict');
}
const contradiction=propagate(guard.concat(207),true);requireThat(contradiction.conflict,'missing source implication');verifyHints(guard.concat(207),contradiction.proof);
const root=propagate(guard.concat(-207));
const originalProjection=[];
for(let i=0;i<formula.length;i++){
  const r=formula[i];if(r.some(l=>root.st[Math.abs(l)]===Math.sign(l)))continue;
  const row=r.filter(l=>!root.st[Math.abs(l)]);
  if(row.length&&row.every(l=>Math.abs(l)%2===1))originalProjection.push(row);
}
const oddPrior=root.q.filter(l=>Math.abs(l)%2===1).sort((a,b)=>a-b);
const reverseLocal=l=>Math.sign(l)*(139-(Math.abs(l)-1)/2);
const rows139=originalProjection.map(r=>r.map(reverseLocal)).concat(oddPrior.map(l=>[reverseLocal(l)]));
const projection=rows139.map(r=>r.join(' ')+' 0').join('\n')+'\n';
const proj=path.resolve(baseDir,'projected-original.cnf');requireThat(fs.readFileSync(proj,'utf8')===projection,'immutable projected source rows');
function ranks(rank,prefix){
  const result=spawnSync(exe,[proj,String(rank),'1200000000',...prefix.map(String)],{encoding:'utf8',maxBuffer:512*1024*1024});
  requireThat(!result.error&&result.status===0,'incomplete source enumeration '+result.stderr);
  const [nodes,count,complete]=result.stderr.trim().split(/\s+/).map(Number);
  const profiles=result.stdout.trim()?result.stdout.trim().split('\n').map(x=>x.trim().split(/\s+/).map(Number)):[];
  requireThat(complete===1&&Number.isSafeInteger(nodes)&&profiles.length===count,'incorrect enumeration framing');
  return {nodes,profiles};
}
if(mode==='self-test'){
  const t12=ranks(12,[1]);requireThat(t12.profiles.length===1&&t12.profiles[0].join(',')==='31,65,91,93,111,137,169,179,213,215,241,275','failed rank12 control');
  const t13=ranks(13,[1,17,18]),expected=seen13.filter(p=>p.includes(241)&&p.includes(243));
  requireThat(JSON.stringify(t13.profiles)===JSON.stringify(expected),'failed independent rank13 control');
  console.log('Controls',t12.nodes,t13.nodes,'four exact rank13 profiles');process.exit(0);
}
const [second,third,fourth]=extra.map(Number),prefix=[1,second,third,fourth],obs=ranks(14,prefix),records=[],totals={subsumed:0,rup:0,ap:0,unresolved:0,words:0};
for(const cells of obs.profiles){
  requireThat(cells.length===14&&new Set(cells).size===14,'wrong exact population');
  const red=new Set(cells),reversed=cells.map(l=>(277-l)/2).reverse();
  requireThat(prefix.every((x,i)=>reversed[i]===x),'wrong disjoint prefix');
  requireThat(oddPrior.every(l=>red.has(Math.abs(l))===(l>0)),'lost fixed odd value');
  requireThat(originalProjection.every(row=>row.some(l=>red.has(Math.abs(l))===(l>0))),'projection violation');
  for(const [width,needed] of [[62,4],[69,5],[85,6],[102,8]]){
    let count=0;for(let j=0;j<width;j++)if(red.has(2*j+1))count++;
    requireThat(count>=needed,'density bound');for(let s=1;s+width<=139;s++){
      if(red.has(2*s-1))count--;if(red.has(2*(s+width)-1))count++;requireThat(count>=needed,'translated density');
    }
  }
  const earlier=cells.map((_,j)=>smaller.get(cells.filter((__,k)=>k!==j).join(','))).find(i=>i!==undefined);
  if(earlier!==undefined){records.push({red:cells,source13:earlier});totals.subsumed++;continue}
  const full=[...new Set(guard.concat(Array.from({length:139},(_,i)=>2*i+1).map(l=>red.has(l)?l:-l)))];
  const unit=propagate(full,true);
  if(unit.conflict){
    verifyHints(full,unit.proof);records.push({red:cells,original_hints:unit.proof});totals.rup++;continue;
  }
  const hit=search(full,250000);
  if(hit.capped||hit.model){
    if(hit.model){const m=new Set(hit.model);requireThat(formula.every(c=>c.some(l=>m.has(Math.abs(l))===(l>0))),'bad candidate')}
    records.push({red:cells,unresolved:true,model:hit.model,capped:hit.capped});totals.unresolved++;continue;
  }
  const raw=Buffer.alloc(2*hit.words.length);hit.words.forEach((w,i)=>raw.writeUInt16LE(w,2*i));
  const audit=verify(raw,full);requireThat(audit.nodes===hit.words.length&&audit.conflicts===hit.conflicts,'ordinal check');
  records.push({red:cells,source_ordinals:hit.words,conflicts:audit.conflicts,raw_sha256:sha(raw)});
  totals.ap++;totals.words+=hit.words.length;
}
const pack=zlib.gzipSync(Buffer.from(records.map(q=>JSON.stringify(q)+'\n').join('')),{level:9});
fs.mkdirSync(output,{recursive:true});const key=prefix.join('-');
fs.writeFileSync(path.join(output,key+'.jsonl.gz'),pack);
const receipt={case:1242,rank:14,prefix,nodes:obs.nodes,profiles:obs.profiles.length,counts:totals,gzip_sha256:sha(pack),source:sha(formulaBytes),roster:sha(rosterBytes),projection:sha(projection),whole_H4_proved:false};
fs.writeFileSync(path.join(output,key+'.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt));
