"use strict";
const {seedApex,growApex,canonicalTwinParent,verifyFamily}=require("./verify-sharp-upper.js");
function noIndependentFour(link){for(let i=0;i<link.length;i++)for(let j=0;j<i;j++)if(!(link[i]>>j&1))for(let k=0;k<j;k++)if(!(link[i]>>k&1)&&!(link[j]>>k&1))for(let l=0;l<k;l++)if(!(link[i]>>l&1)&&!(link[j]>>l&1)&&!(link[k]>>l&1))return false;return true;}

function activeFour(words,n,d){const t=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)t.push([i,j,k]);const hist={};let count=0,bad=[];for(const [id,w] of words.entries()){const links=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<t.length;i++)if(w[i]==="1"){const e=t[i];for(const x of e){const [y,z]=e.filter(v=>v!==x);links[x][y]|=1<<z;links[x][z]|=1<<y;}}for(let x=0;x<n;x++){const a=links[x];let deg=0;for(let j=0;j<n;j++)for(let i=0;i<j;i++)deg+=a[i]>>j&1;if(deg!==d)continue;count++;let ind=0;for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(i!==x&&j!==x&&!(a[i]>>j&1))for(let k=j+1;k<n;k++)if(k!==x&&!(a[i]>>k&1)&&!(a[j]>>k&1))for(let l=k+1;l<n;l++)if(l!==x&&!(a[i]>>l&1)&&!(a[j]>>l&1)&&!(a[k]>>l&1))ind++;hist[ind]=(hist[ind]||0)+1;if(ind===0)bad.push([id,x]);}}return {count,hist,bad};}
function makeParent(w,n,v){const old=Array.from({length:n},(_,i)=>i).filter(x=>x!==v),link=Array(n-1).fill(0),core=[];let pos=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){const e=[i,j,k];if(w[pos++]==="0")continue;if(e.includes(v)){const [a,b]=e.filter(x=>v!==x).map(x=>old.indexOf(x));link[a]|=1<<b;link[b]|=1<<a;}else core.push(e.map(x=>1<<old.indexOf(x)).reduce((a,b)=>a|b,0));}return {n:n-1,core:core.sort((a,b)=>a-b),link};}
function certifyThree(codes,high12,ordinary13,ordinary14High,ordinary14Near){
  const start=t=>seedApex(codes,t,noIndependentFour), grow=(ps,e,z,m)=>growApex(ps,e,z,m,noIndependentFour);
  const a72=start(72),a71=start(71),b99=grow(a72.types,99,72,75);
  const b98=grow([...a71.types,...a72.types],98,72,75);
  const c132=grow(b99.types,132,99,102),c131=grow([...b98.types,...b99.types],131,99,102);
  const low=[activeFour(high12.s12e136,12,34),activeFour(high12.s12e135,12,35)];
  const d170=grow([...c131.types,...c132.types],170,132,136);
  const high=activeFour(ordinary13,13,42);
  const e216=grow(d170.types,216,170,174);
  if(low.some(x=>x.bad.length)||high.bad.length||e216.raw)throw Error("A boundary obstruction failed");
  const witness=d170.types[0]; if(!witness)throw Error("Missing order-thirteen witness");
  const five15=[activeFour(ordinary14High,14,49),activeFour(ordinary14Near,14,50)];
  if(five15.some(x=>x.bad.length))throw Error("Endpoint-degree obstruction failed");
  const thirteen=activeFour(high12.s12e134,12,36);
  const starts=thirteen.bad.map(([id,v])=>makeParent(high12.s12e134[id],12,v));
  const found=grow(starts,215,170,174);const actual=found.types[0];if(!actual)throw Error("Missing marked size-215 witness");
  verifyFamily(actual,215);if(!noIndependentFour(actual.link))throw Error("Wrong witness independence");
  const clean=x=>({nodes:x.nodes,labelled:x.raw,types:x.types.length});
  return {counts:[a72,a71,b99,b98,c132,c131,d170,e216].map(clean),ordinary12Exclusions:low.map(z=>z.count),
    ordinary13Exclusions:high.count,ordinary14Exclusions:five15.map(z=>z.count),
    caps:{13:170,14:215,15:269},remaining15at269:{endpointDegree:[51,52],ordinaryParentEdges:[218,217]},
    order13Witness:witness,order14Witness:actual,complete170:d170.types};
}
module.exports={noIndependentFour,makeParent};
if(require.main===module){
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const wd=path.resolve(__dirname,"../../../..");const textFile=p=>fs.readFileSync(p,"utf8").trim().split(/\s+/);
const gzFile=p=>zlib.gunzipSync(fs.readFileSync(p)).toString("utf8");
const codes=fs.readFileSync(path.resolve(__dirname,"../records.tsv"),"utf8").trim().split("\n").map(r=>Number(r.split("\t")[0]));
const h12=JSON.parse(gzFile(path.join(wd,"signed-thirteen/ten-holes/parents/zip12.json.gz")));
const proot=path.join(wd,"sixteen/ordinary336-exclusion");
const a=certifyThree(codes,h12,textFile(path.join(proot,"ordinary174.txt")),textFile(path.join(proot,"ordinary220.txt")),
  gzFile(path.join(wd,"sixteen/ordinary273-generation/ordinary219.txt.gz")).trim().split(/\s+/));
assert.deepEqual(a,JSON.parse(fs.readFileSync(path.join(__dirname,"independence-three.json"),"utf8")));
console.log(JSON.stringify({...a,complete170:a.complete170.length}));
}
