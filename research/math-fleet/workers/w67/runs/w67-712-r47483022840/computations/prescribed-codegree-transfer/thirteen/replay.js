"use strict";
function markedScan(n,words,e){
 const tri=[],pairs=[],quad=[],M=(a,b,c)=>1<<a|1<<b|1<<c;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairs.push(1<<a|1<<b);for(let c=b+1;c<n;c++){tri.push(M(a,b,c));for(let d=c+1;d<n;d++)quad.push([M(a,b,c),M(a,b,d),M(a,c,d),M(b,c,d)]);}}
 const index=new Map(tri.map((m,i)=>[m,i])),qids=quad.map(q=>q.map(m=>index.get(m))),pids=pairs.map(p=>tri.map((m,i)=>(p&m)===p?i:-1).filter(i=>i>=0));
 let hist=Array(n-1).fill(0);for(const w of words){if(w.length!==tri.length||w.split("1").length-1!==e||!/^[01]+$/.test(w))throw Error("word structure");
  for(const q of qids)if(q.every(i=>w[i]==="1"))throw Error("ordinary tetrahedron");for(const list of pids){let c=0;for(const i of list)if(w[i]==="1")c++;hist[c]++;}}
 return {types:words.length,quadruples:quad.length*words.length,pairs:pairs.length*words.length,codegree:hist};
}
function allAlpha(words,n){const T=[],size=new Uint8Array(1<<n);for(let m=1;m<size.length;m++)size[m]=1+size[m&(m-1)];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)T.push(1<<a|1<<b|1<<c);let hist={},witness=[];for(const [index,word] of words.entries()){let E=T.filter((_,i)=>word[i]==="1");for(let v=0;v<n;v++){const l=E.filter(m=>m>>v&1).map(m=>m^1<<v);let k=0,X;for(let m=0;m<size.length;m++)if(!(m>>v&1)&&size[m]>k&&!l.some(p=>(m&p)===p)){k=size[m];X=m;}hist[k]=(hist[k]||0)+1;if(k>=5)witness.push({index,v,k,X});}}return {hist,witness};}
function verify(words101,words102,words173,words174,witness){
 const n=13,value=[170,171,172,173,174,174,174,174,174,173,171,168],previous=[132,133,134,135,136,136,136,136,135,133,130],T=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)T.push(1<<a|1<<b|1<<c);
 const totals=[words101,words102,words173,words174].map(w=>w.length);if(totals.join()!=="2732,40,13577,138")throw Error("source totals");
 const high={173:markedScan(13,words173,173),174:markedScan(13,words174,174)},alpha={101:allAlpha(words101,11).hist,102:allAlpha(words102,11).hist};
 if(high[174].codegree[9]||high[173].codegree[9]!==2306||Math.max(...Object.keys(alpha[101]).map(Number))!==5||Math.max(...Object.keys(alpha[102]).map(Number))!==4)throw Error("upper prerequisite");
 const positive=[];for(const [c,F] of Object.entries(witness)){const S=new Set(F);if(S.size!==value[c]||F.filter(x=>(x&3)===3).length!==+c||F.some(x=>!T.includes(x)))throw Error("witness signature");const w=T.map(x=>S.has(x)?"1":"0").join("");const r=markedScan(n,[w],value[c]);positive.push({c:+c,edges:F.length,quadruples:r.quadruples});}
 return {order:13,maxima:value,previous,genericUpper:value.map((_,c)=>Math.min(174,170+c,Math.floor((272+c*(previous[c-1]||0)+(11-c)*(previous[c]||0))/10))),high,alpha,positive,oneOutsider:{trial:172,codegree:10,capacity:65,lossCases:Array.from({length:6},(_,l)=>({loss:l,oldEmin:97+l,minimumOrphanDegree:22+l,maximumOrphanDegree:45-(10-l)*(9-l)/2,minimumIndependentSet:10-l}))}};
}
if(typeof module!=="undefined"&&require.main===module){const fs=require("node:fs"),gzip=require("node:zlib"),files=process.argv.slice(2);function ws(p){let x=fs.readFileSync(p);if(p.endsWith(".gz"))x=gzip.gunzipSync(x);return x.toString("utf8").trim().split(/\r?\n/);}console.log(JSON.stringify(verify(...files.slice(0,4).map(ws),JSON.parse(fs.readFileSync(files[4],"utf8"))),null,2));}
