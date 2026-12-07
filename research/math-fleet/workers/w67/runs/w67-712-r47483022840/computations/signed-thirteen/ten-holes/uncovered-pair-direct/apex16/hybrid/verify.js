"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const {seedApex,growApex,canonicalTwinParent,verifyFamily}=require("../verify-sharp-upper.js");
const {noIndependentFour,makeParent}=require("../verify-independence-three.js");
function popcount(x){let n=0;while(x){n++;x&=x-1;}return n;}
function directParents(wordsByCount,n,target,cap){
 const tri=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)tri.push([a,b,c]);
 const found=new Map(),summary=[];
 for(const e of Object.keys(wordsByCount).map(Number).sort((a,b)=>a-b)){
  const words=wordsByCount[e];let centerCandidates=0,deck=0,eligible=0;
  for(const w of words){const deg=Array(n).fill(0),cd=Array.from({length:n},()=>Array(n).fill(0));for(let j=0;j<tri.length;j++)if(w[j]==="1"){const [a,b,c]=tri[j];deg[a]++;deg[b]++;deg[c]++;cd[a][b]++;cd[b][a]++;cd[a][c]++;cd[c][a]++;cd[b][c]++;cd[c][b]++;}
   for(let v=0;v<n;v++){if(deg[v]!==target-e)continue;centerCandidates++;if(deg.some((x,j)=>j!==v&&x+cd[j][v]<target-cap))continue;deck++;const p=makeParent(w,n,v);if(!noIndependentFour(p.link))continue;eligible++;verifyFamily(p,target);const {key,...z}=canonicalTwinParent(p);found.set(key,z);}
  }summary.push({edges:e,roster:words.length,centerCandidates,deck,eligible});
 }return {summary,types:[...found.values()]};
}
function packMarked(parent){
 const {n,link,core}=parent;const ed=new Set(core);let w=0n,pos=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,pos++)if(ed.has(1<<a|1<<b|1<<c))w|=1n<<BigInt(pos);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++,pos++)if(link[a]>>b&1)w|=1n<<BigInt(pos);
 return w.toString(16).padStart(Math.ceil(pos/4),"0");
}
function unpackMarked(w,n){
 const t=BigInt("0x"+w),core=[],link=Array(n).fill(0);let i=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,i++)if(t&(1n<<BigInt(i)))core.push(1<<a|1<<b|1<<c);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++,i++)if(t&(1n<<BigInt(i))){link[a]|=1<<b;link[b]|=1<<a;}return{n,core:core.sort((a,b)=>a-b),link};
}
function e130Candidates(parents){const h={all:parents.length,nonregular:0,regular:0,rest:0};const pcount=x=>{let y=0;for(;x;x&=x-1)y++;return y};const selected=[];for(const p of parents){const ds=p.link.map(pcount),old=ds.reduce((a,b)=>a+b)/2;if(old<=23){h.nonregular++;selected.push(p)}else if(old===24&&ds.filter(x=>x===5).length===6&&ds.filter(x=>x===6).length===3){h.regular++;selected.push(p)}else h.rest++;}return {h,selected}}
function regular130(parents){
 const allTypes=new Map();let searchNodes=0,trees=0,raw=0;
 for(const p of parents){
  const n=9,full=511,dl=p.link.map(popcount),oldLink=dl.reduce((s,x)=>s+x)/2,k=30-oldLink;
  const oldDegree=dl.map((d,v)=>2*d+p.core.filter(t=>t>>v&1).length);
  const ban=Array.from({length:n},()=>Array(n).fill(0));
  for(const t of p.core){const [a,b,c]=Array.from({length:n},(_,i)=>i).filter(i=>t>>i&1);for(const [i,j,w] of [[a,b,c],[b,a,c],[a,c,b],[c,a,b],[b,c,a],[c,b,a]])ban[i][j]|=1<<w;}
  const forbidden=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!(p.link[a]>>b&1))for(let c=b+1;c<n;c++)if(!(p.link[a]>>c&1)&&!(p.link[b]>>c&1))forbidden.push(1<<a|1<<b|1<<c);
  for(let to=0;to<=full;to++){
   if(popcount(to)!==k||forbidden.some(t=>(t&to)===0))continue;
   if(dl.some((d,v)=>d+((to>>v)&1)>k))continue;
   const req=oldDegree.map((d,v)=>33-d-2*((to>>v)&1));
   const allowed=p.link.map((row,v)=>(full^(1<<v))&~((to>>v&1)?row&to:0));
   if(req.some((r,v)=>r<0||r>popcount(allowed[v])))continue;
   trees++;
   function complete(left,cand,need,rows){
    searchNodes++;if(!left){
     const core=p.core.slice();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rows[i]>>j&1)core.push(1<<i|1<<j|1<<n);
     const link=p.link.map((row,i)=>row|(((to>>i)&1)<<n));link.push(to);
     const child={n:n+1,core:core.sort((a,b)=>a-b),link};verifyFamily(child,130);
     const {key,...val}=canonicalTwinParent(child);allTypes.set(key,val);raw++;return;}
    let v=-1,best=100,parity=0;
    for(let i=0;i<n;i++)if(left>>i&1){const avail=popcount(cand[i]&left),r=need[i];if(r<0||r>avail)return;parity+=r;const score=Math.min(r,avail-r)*8+avail;if(score<best){best=score;v=i;}}
    if(parity&1)return;const possible=cand[v]&left;
    for(let subset=possible;;subset=(subset-1)&possible){
     if(popcount(subset)===need[v]){
      const nc=cand.slice(),nn=need.slice(),nr=rows.slice();nr[v]|=subset;
      for(let i=0;i<n;i++)if(subset>>i&1){nn[i]--;nr[i]|=1<<v;nc[i]&=~(ban[v][i]&subset);}
      complete(left^(1<<v),nc,nn,nr);
     }if(!subset)break;
    }
   }
   complete(full,allowed,req,Array(n).fill(0));
  }
 }
 return {trees,nodes:searchNodes,raw,types:[...allTypes.values()]};
}
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"receipt.json"),"utf8"));
const wd=path.resolve(__dirname,"../../../../..");
const bits=p=>zlib.gunzipSync(fs.readFileSync(p)).toString("ascii").trim().split(/\s+/);
const ten=Object.fromEntries([73,74,75].map(e=>[e,bits(path.join(wd,"signed-thirteen/ten-holes/unsigned-ten-high/E"+e+".txt.gz"))]));
const high11=JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(wd,"eighteen/maximal-G/E101-H9/ordinary11.json.gz"))).toString("utf8"));
const words=expected.packedFiles.flatMap(row=>{
  const data=fs.readFileSync(path.join(__dirname,row.name));const oid=require("node:crypto").createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");
  assert.equal(oid,row.git_blob);const a=data.toString("ascii").trim().split("\n");assert.equal(a.length,row.lines);return a;
});
assert.equal(new Set(words).size,expected.union);
const parents=words.map(w=>unpackMarked(w,9));
for(const p of parents){verifyFamily(p,97);assert(noIndependentFour(p.link));}
if(process.argv.includes("--rebuild97")){
  const c=fs.readFileSync(path.join(__dirname,"../../records.tsv"),"utf8").trim().split("\n").map(r=>Number(r.split("\t")[0]));
  const at71=seedApex(c,71,noIndependentFour),at72=seedApex(c,72,noIndependentFour);
  const upper=growApex([...at71.types,...at72.types],97,72,75,noIndependentFour);
  const direct=directParents(ten,10,97,70);
  assert.deepEqual(direct.summary,expected.lower.ordinary);assert.equal(upper.raw,expected.upper.labelled);
  assert.deepEqual([...upper.types,...direct.types].map(packMarked).sort(),words);
}
const low=directParents({101:high11.s11e101,102:high11.s11e102},11,130,97);
assert.equal(low.types.length,0);assert.deepEqual(low.summary,expected.fallback130.endpoint28or29);
const sub=e130Candidates(parents);const reg=regular130(sub.selected);
assert.equal(sub.selected.length,expected.fallback130.regular30.parents);
assert.equal(reg.nodes,expected.fallback130.regular30.nodes);assert.equal(reg.raw,expected.fallback130.regular30.raw);
assert.deepEqual(reg.types.map(packMarked).sort(),expected.fallback130.regular30.roster.map(packMarked).sort());
console.log(JSON.stringify({marked97:parents.length,endpoint28or29:low.types.length,regular30:{nodes:reg.nodes,raw:reg.raw,types:reg.types.length}}));
