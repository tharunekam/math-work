'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto'),base=__dirname,text=s=>fs.readFileSync(path.join(base,s),'utf8'),read=s=>JSON.parse(text(s));
const primary=require('./primary/marked.cjs'),dual=require('./independent.cjs');
const words=zlib.gunzipSync(fs.readFileSync(path.join(base,'ordinary273.txt.gz'))).toString('ascii');
if(crypto.createHash('sha256').update(words).digest('hex')!=='2e505ce8cc8c99020d39d00fd2c5756170f1af438693b98208d7cc790c11a31f')throw Error('source roster checksum');
function physical(w,rows){
 const n=rows.length,c=Array(n).fill(0),d=rows.map(s=>s.toString(2).replaceAll('0','').length),ordinary=new Set();let p=0;
 for(let a=0;a<n;a++){if(rows[a]>>a&1)throw Error('loop');for(let b=a+1;b<n;b++){if((rows[a]>>b&1)&&(rows[b]>>a&1))throw Error('opposition');
 for(let k=b+1;k<n;k++){const T=[a,b,k],m=T.reduce((s,v)=>s|1<<v,0);let present=w[p++]==='1';
 if(present){ordinary.add(m);for(const x of T)if(T.every(y=>x===y||(rows[x]>>y&1)))c[x]++;}}}}
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let k=b+1;k<n;k++)for(let l=k+1;l<n;l++){
 const vs=[a,b,k,l],mask=vs.reduce((s,v)=>s|1<<v,0);if(vs.every(y=>ordinary.has(mask^1<<y)))throw Error('control tetrahedron');}
 const counts=[0,0,0,0];for(let a=0;a<n;a++){const ix=d[a]===4&&c[a]===0?0:d[a]===5&&c[a]===0?1:d[a]===6&&c[a]===0?2:d[a]===6&&c[a]===1?3:-1;if(ix<0)throw Error('physical class');counts[ix]++;}
 if(counts.join()!=='1,10,1,3')throw Error('histogram');
}
const ctl=read('control.json');physical(ctl.word,ctl.originalRows);
for(const [make,solve] of [[primary.markedDomains,primary.solve],[dual.alternateDomains,dual.conflict]]){const b=solve(make(ctl.word));if(b.status!=='SAT')throw Error('rejected known positive');physical(ctl.word,b.witness.rows);}
const mode=process.argv[2]??'all',only=process.argv[3]===undefined?null:Number(process.argv[3]);
const dfirst=read('dual-receipts/first-thousand/receipt.json').rows,dd=new Map;
function ref(i){if(i<1000)return dfirst[i];const f=Math.floor(i/500)*500;if(!dd.has(f))dd.set(f,read('dual-receipts/range-'+f+'.json'));return dd.get(f)[i-f];}
const W=words.trimEnd().split('\n');if(W.length!==23712)throw Error('count');
let total=0,independent=0,tested=0;
for(let f=0;f<W.length;f+=1000){if(only!==null&&only!==f)continue;
 const rec=read('primary/part-'+String(f).padStart(5,'0')+'/receipt.json');if(rec.first!==f||rec.rows.length!==Math.min(1000,W.length-f))throw Error('shard');
 for(let j=0;j<rec.rows.length;j++){const i=f+j,w=W[i];if(!/^[01]{455}$/.test(w)||w.split('1').length!==274)throw Error('word');
 if(mode!=='dual'){const r=primary.solve(primary.markedDomains(w));if(r.status!=='UNSAT'||r.nodes!==rec.rows[j])throw Error('primary '+i);total+=r.nodes;}
 if(mode!=='primary'){const dom=dual.alternateDomains(w),r=dual.conflict(dom);if(r.status!=='UNSAT'||r.nodes!==ref(i))throw Error('independent '+i);independent+=r.nodes;}
 tested++;}
}
console.log(JSON.stringify({tested,primaryNodes:total,independentNodes:independent,positiveControls:2}));
