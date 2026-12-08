"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),sha=s=>crypto.createHash("sha256").update(s).digest("hex");
const {extended,seed}=require("../../replay-rank-five-2p50.cjs");
const body=fs.readFileSync(path.join(__dirname,"../../wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0];
const model=Function(body.replace("const rFloor=1n<<48n","const rFloor=1n<<52n")+";return makeWideTail")()({rank:5,minRRoot:2**56});
function knownOrSymbolic(row,lower,upper,k,model) {
const first=(1n<<50n)-1n,cut=(1n<<BigInt(k))-1n,rFloor=1n<<52n,simpleFloor=1n<<56n;
if(BigInt(upper)>=BigInt(lower)||cut>=2n*13313n**6n-1n||cut>=2n*rFloor*rFloor||cut>=1n<<85n)throw Error("invalid bound");
const n=row.map(BigInt),fix=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
let a=4194304n,b=4196191n,tips=[31n,223n,607n];for(const q of n){a*=q+1n;b*=q;tips=[...tips.filter(p=>(q+1n)%p!==0n),q]}
const named=model.candidates(n,first,cut-1n).filter(q=>a*(q+1n)<b*q).map(String);
const maxJ=cut/(rFloor+1n);let raw=[1n];for(const f of fix){const old=raw.slice();for(const d of old)for(let t=d*f;t<=maxJ;t*=f)raw.push(t)}
for(const p of tips){const old=raw.slice();for(const d of old)if(d*p<=maxJ)raw.push(d*p)}
const choices=new Set();for(const d of raw)for(let j=2n*d;j<=maxJ;j*=2n)choices.add(j);
const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x},res=13313n,step=39936n,forms=[];
for(const j of [...choices].sort((x,y)=>x<y?-1:1)){if(j%3n!==1n||gcd(j*res-1n,step)!==1n)continue;
const r0=(simpleFloor+j)/j,lo=r0>rFloor?r0:rFloor+1n,hi=cut/j,firstK=(lo-res+step-1n)/step,lastK=(hi-res)/step;if(firstK>lastK)continue;const l=res+step*firstK,h=res+step*lastK;
if(l<=rFloor||j*l-1n<=simpleFloor||j*h-1n>=cut)throw Error("bad endpoints");forms.push([String(j),String(firstK),String(lastK)])}
return {named,forms};}
const meta=read("manifest.json"),prior=read("../summary.json"),all=[],saved=[];
for(const m of meta.files){const txt=fs.readFileSync(path.join(__dirname,m.name),"utf8");assert.equal(sha(txt),m.sha256);saved.push(...JSON.parse(txt));}
for(const f of fs.readdirSync(path.join(__dirname,"..")).filter(f=>/^range-\d+\.json$/.test(f)).sort()){all.push(...read("../"+f).records)}
let cursor=0;for(const shard of prior.sources){const rows=extended.boundedExtension(seed.kept.slice(shard.seed,shard.seed+1),21,2**50-1).survivors.filter(q=>q.length===19);assert.equal(sha(rows.map(x=>x.join(",")).join("\n")+"\n"),shard.sha256);for(let i=0;i<rows.length;i++){const [lo,hi,k]=all[shard.start+i];if(k<=50)continue;const result=knownOrSymbolic(rows[i],lo,hi,k,model);assert.deepEqual(saved[cursor++],[shard.seed,i,k,result.named,result.forms]);}}assert.equal(cursor,meta.rows);console.log("Recovered",cursor,"interval enumerations");
