// Replay the complete 111-root order-seven four-hue classification.
// node seven-root-direct/check.mjs <six-distance-facets-directory> [output-directory]
import {readFileSync,writeFileSync,mkdirSync,readdirSync} from "node:fs";
import {join} from "node:path";
const rootDir=process.argv[2];
const read=p=>readFileSync(join(rootDir,p),"utf8").replaceAll("\r\n","\n");
const object=p=>JSON.parse(read(p));
const tables={4:[],5:[],6:[]};
for(const name of readdirSync(join(rootDir,"lower-direct")).filter(v=>v.endsWith(".pack"))){
  const n=parseInt(name.split("-")[1]);let r=-1;
  for(const row of read("lower-direct/"+name).trim().split("\n")){
    if(row.startsWith("#")){r=Number(row.slice(1));tables[n][r]=[];}else tables[n][r].push(row);
  }
}
const produce=(function ({tables,sources,oldRoots,seven,forbidden,base4,base5}) {
const range=n=>Array.from({length:n},(_,i)=>i),rank=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1};
const edges=Array.from({length:9},(_,n)=>range(n).flatMap(i=>range(n).slice(i+1).map(j=>[i,j])));
const subsets=(n,k)=>{const found=[];function rec(p,j){if(p.length===k){found.push(p);return}for(let i=j;i<n;i++)rec([...p,i],i+1)}rec([],0);return found};
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]];
const powers=[1,4,16,64,256,1024,4096,16384],pack=a=>a.reduceRight((v,c)=>16*v+c,0),unpack=(x,k)=>range(k).map(i=>Math.floor(x/16**i)%16), code=a=>a.reduceRight((v,c)=>4*v+c,0);
const ordLen=w=>(1+Math.sqrt(1+8*w.length))/2,hueCount=w=>1+Math.max(...w.split('').map(Number));
const computed={};
for(const [n,sections] of Object.entries(tables)){computed[n]=sections.map(rs=>rs.map(row=>row.split('/').map(c=>parseInt(c,36))));}
const positives={4:base4,5:base5,6:oldRoots};
const sourceSpec=sources.map(w=>[ordLen(w),hueCount(w)]);
function roll(w,n){
 let P=range(n),H=[0,1,2,3],old=0;
 for(let m=4;m<=n;m++){
   const inv=Array(4);H.forEach((x,i)=>inv[x]=i);
   const now=m===4?edges[4].map(([i,j])=>inv[w[rank(n,P[i],P[j])]]):range(m-1).map(i=>inv[w[rank(n,P[i],P[m-1])]]);
   const [val,s,t]=computed[m][old][code(now)];
   const kept=val>=0,z=kept?val:-1-val,nn=kept?m:sourceSpec[z][0],kk=kept?hueCount(positives[m][z]):sourceSpec[z][1];
   const next=unpack(s,nn).map(i=>P[i]),hs=unpack(t,kk);
   if(!kept)return {z:val,s:next,h:hs.map(c=>H[c])};
   let seen=new Set(hs);for(let i=0;i<4;i++)if(!seen.has(i))hs.push(i);
   P=next.concat(P.slice(m));H=hs.map(c=>H[c]);old=z;
 }
 return {z:old,s:P,h:H};
}
const sevenSource=sources.indexOf(forbidden);if(sevenSource<0)throw Error('missing order seven obstruction');
const absDict=new Map();
for(const [z,w] of [...seven.map((w,k)=>[k,w]),[-1-sevenSource,forbidden]]){
 const ar=w.split('').map(Number),k=hueCount(w);
 for(const p of perm(range(7))){const inv=Array(7);p.forEach((v,i)=>inv[v]=i);
  const h=Array(4).fill(-1);let c=0,key=0;
  for(const [i,j]of edges[7]){let a=ar[rank(7,inv[i],inv[j])];if(h[a]<0)h[a]=c++;key=4*key+h[a]}
  if(!absDict.has(key))absDict.set(key,[z,p,h.slice(0,k)]);
 }
}
let checksum={roots:oldRoots.length,raw:0,positive:0,signed:{},hereditary:0};let out=[];const windows=subsets(7,6).filter(z=>z.includes(6)).map(p=>[p,edges[6].map(([i,j])=>rank(7,p[i],p[j]))]);
for(let root=0;root<oldRoots.length;root++){
  let answers=[];const original=oldRoots[root].split('').map(Number);
  for(let raw=0;raw<4096;raw++){const w=edges[7].map(([i,j])=>j===6?Math.floor(raw/powers[i])%4:original[rank(6,i,j)]);let chosen=null;
    for(const [p,plan] of windows){const local=roll(plan.map(j=>w[j]),6);if(local.z<0){chosen={z:local.z,s:local.s.map(i=>p[i]),h:local.h};break}}
    if(!chosen){let back=[],names=Array(4).fill(-1),key=0;for(const c of w){if(names[c]===-1){names[c]=back.length;back.push(c)}key=4*key+names[c]}
      const t=absDict.get(key);if(!t)throw Error('no orbit at '+root+'/'+raw);
      chosen={z:t[0],s:t[1],h:t[2].map(n=>back[n])};checksum.hereditary++}
    const {z,s,h}=chosen,word=z<0?sources[-z-1]:seven[z],m=ordLen(word),k=hueCount(word);
    if(s.length!==m||h.length!==k||new Set(s).size!==m||new Set(h).size!==k)throw Error('invalid maps');
    for(let i=0;i<word.length;i++){const [a,b]=edges[m][i];if(w[rank(7,s[a],s[b])]!==h[+word[i]])throw Error('bad seventh edge')}
    checksum.raw++;if(z>=0)checksum.positive++;else checksum.signed[m]=(checksum.signed[m]||0)+1;
    answers.push([z,pack(s),pack(h)].map(v=>v.toString(36)).join('/'));
  }
  out.push(answers);
}
return {checksum,out};
});
const bad="000112013312233201123";
const result=produce({tables,sources:[...read("six-pin-pair-direct/sources.txt").trim().split("\n"),bad],
  oldRoots:object("six-pin-banks.json").map(b=>b.base),seven:object("seven-anchor-word-banks.json").seven.map(x=>x.word),
  forbidden:bad,base4:object("lower-star-lifts/four-site-orbits.json")["4"].targets.slice(0,-1),
  base5:object("lower-star-lifts/stage-4-4.json").targets.slice(0,269)});
for(let start=0;start<result.out.length;start+=8){
  const name="roots-"+start+"-"+Math.min(start+7,110)+".pack";
  const body=result.out.slice(start,start+8).flatMap((rows,offset)=>["#"+(start+offset),rows.join("\n")]).join("\n")+"\n";
  if(process.argv[3]){mkdirSync(process.argv[3],{recursive:true});writeFileSync(join(process.argv[3],name),body);}
  else if(read("seven-root-direct/"+name)!==body)throw Error("stored rows disagree: "+name);
}
console.log(JSON.stringify(result.checksum,null,2));
