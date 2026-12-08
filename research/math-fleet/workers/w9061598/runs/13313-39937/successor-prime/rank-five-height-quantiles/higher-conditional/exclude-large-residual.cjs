"use strict";
const path=require("node:path"),fs=require("node:fs"),assert=require("node:assert/strict");
const {rows,g75}=require("./replay.cjs");
function raiseBand(graph,rows,from,to,high,rmin,limitEach=200000,cap=32){const subs=graph.candidates,vs=[...graph.roots.map(BigInt),...subs.map(r=>BigInt(r.q))],ix=new Map(vs.map((q,j)=>[String(q),j])),sup=subs.map(s=>s.support.map(q=>ix.get(q))),L=(1n<<BigInt(from))-1n,T=(1n<<BigInt(to))-1n,lo=vs.findIndex(q=>q>=L),end0=vs.findIndex(q=>q>=T),end=end0<0?vs.length:end0;let H=1n<<400n;const kval=[(H+1n)**5n*(rmin*rmin+1n),H**5n*rmin*rmin],reserved=high.filter(e=>e>=to),reserve=reserved.reduce(([n,d],e)=>{let v=1n<<BigInt(e);return [n*v,d*(v-1n)]},kval),table=Array.from({length:33},(_,i)=>[(T+1n)**BigInt(i),T**BigInt(i)]);const nextSeed=[];
 for(let ei=0;ei<rows.length;ei++){const row=rows[ei],t0=new Set([0,1,2]);let rn=4194304n,rd=4196191n;for(let k=0;k<row.low.length;k++){const j=ix.get(row.low[k]),p=vs[j];if(!p||p>=L)throw Error('bad incoming label');rn*=p+1n;rd*=p;if(k){for(const q of sup[j-3])if(!t0.delete(q))throw Error('bad incoming tip');t0.add(j)}}const possible=new Set(t0),future=[];for(let j=lo;j<end;j++){if(!sup[j-3].every(t=>possible.has(t)))continue;future.push(j);possible.add(j)}let nodes=0,over=0,forced=0,aborted=false,witnesses=[];function visit(start,tips,n,d,chosen){if(aborted||++nodes>limitEach){aborted=true;return}if(n>=d){over++;return}if(row.low.length+chosen.length===cap){witnesses.push(chosen.map(j=>String(vs[j])));return}const left=32-row.low.length-chosen.length-reserved.length;if(left<0)throw Error('bad required count');const gapN=n*reserve[0],den=d*reserve[1];if(!left||row.low.length+chosen.length>=cap)return;const gap=den-gapN,maxQ=gap>0n?BigInt(left)*den/gap:T,least=n/(d-n)+1n;for(let k=start;k<future.length;k++){const j=future[k],p=vs[j];if(p<least)continue;if(p>maxQ){forced++;break}if(!sup[j-3].every(q=>tips.has(q)))continue;const t=new Set(tips);for(const x of sup[j-3])t.delete(x);t.add(j);visit(k+1,t,n*(p+1n),d*p,[...chosen,j]);if(aborted)return}}visit(0,t0,rn,rd,[]);nextSeed.push({input:ei,nodes,over,forced,aborted,witnesses,reachable:future.length})
 }return nextSeed}
function sparseOrbit(c63,front){const all=[...new Set([...c63,...front,...['3','5','7','19','31','223','607']])].map(BigInt).sort((a,b)=>a<b?-1:1);function product(xs){let row=xs;while(row.length>1){const nxt=[];for(let i=0;i<row.length;i+=2)nxt.push(row[i]*(row[i+1]??1n));row=nxt}return row[0]}const D=product(all),bases=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],fixed=[(13313n**64n+1n)/2n,(39937n**64n+1n)/2n,(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n)];function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}const out=[];for(let i=0;i<2;i++){const b=bases[i],start=[3,8][i],small=[];const vals=all.map(q=>(b+3n)/4n%q);for(let k=0;;k++){if(k>=start){const K=(b**(1n<<BigInt(k))+3n)/4n;if(K>D){small.push({k,larger:true,layerBits:K.toString(2).length});break}let g=1n;const hits=[];for(let j=0;j<all.length;j++){const d=gcd(vals[j],all[j]);if(d>1n){g*=d;hits.push([String(all[j]),String(d)])}}if(K%g||g===K)throw Error('possible covered secondary '+k);small.push({k,hits,gcd:String(g),remainingBits:(K/g).toString(2).length})}for(let j=0;j<all.length;j++){const q=all[j],x=vals[j];vals[j]=((4n*x*x-6n*x+3n)%q+q)%q}}out.push({base:String(b),small})}return {moduli:all.length,poolBits:D.toString(2).length,fixedGcd:fixed.map(n=>String(gcd(D%n,n))),variables:out}}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function scalar(t,e,n){
 let x=2n,y=t;
 for(const bit of e.toString(2)){
   const cross=(x*y-t)%n;
   if(bit==="0"){x=(x*x-2n)%n;y=cross;}
   else{x=cross;y=(y*y-2n)%n;}
 }
 return (x+n)%n;
}
function quadratic(t,e,n){
 let a=0n,b=1n;
 for(const bit of e.toString(2)){
   const aa=a*a%n,ab=a*b%n,bb=b*b%n,c=(t*aa+2n*ab)%n,d=(bb-aa)%n;
   if(bit==="1"){a=(t*c+d)%n;b=-c;}else{a=c;b=d;}
 }
 return ((t*a+2n*b)%n+n)%n;
}

const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
const prior=read("../../all-depth-regular-pool/large-tips/separation-63.json"),named=read("../../all-depth-regular-pool/large-tips/pool-63.json").labels,known=new Set(named);
const short=rows.map((z,i)=>({i,...z})).filter(z=>z.low.length<21),result=raiseBand(g75,short,69,75,[66,69,75,75,75,75,75,163],2n**73n,350000,21);assert(result.every(z=>!z.aborted));
const unique=new Map();for(const z of rows){if(z.low.length>=21){const a=z.low.slice(0,21);unique.set(a.join(","),a)}}for(const z of result)for(const e of z.witnesses){const a=[...short[z.input].low,...e];assert.equal(a.length,21);unique.set(a.join(","),a)}
const universe=[...new Set([...unique.values()].flat())].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),added=universe.filter(x=>!known.has(x));
const stats={full69:rows.length,short69:short.length,shortNodes:result.reduce((a,z)=>a+z.nodes,0),newFromShort:result.reduce((a,z)=>a+z.witnesses.length,0),distinct:unique.size,labels:universe.length,novel:added.length};assert.deepEqual({stats,universe,added},read("first-21-union.json"));
const e=added.reduce((a,s)=>a*BigInt(s),1n)**16n,degree=16;const fixed=prior.fixed.map(v=>{const N=(BigInt(v.base)**64n+1n)/2n,t=BigInt(v.residue),s=scalar(t,e,N),u=quadratic(t,e,N);assert.equal(u,s);assert.equal(gcd(s-2n,N),1n);return {base:v.base,previous:v.residue,trace:String(s),gcd:"1",bits:e.toString(2).length,degree}});
const variable=sparseOrbit(named,universe);assert.deepEqual(variable.fixedGcd,["1","1","1"]);assert(variable.variables.every(v=>v.small.every(z=>z.larger||z.remainingBits>1)));const record={rank:5,support:45,rUpperStrict:String(1n<<73n),first21:stats,source63:"a4a927d63c3be525105dc786d15987aebac92c38",sparsePrimes:added.length,least:added[0],smallestPowerCoversMax:BigInt(added[0])**16n>(39937n**64n+1n)/2n+1n,traceMethodsAgree:true,fixed,variable};assert(record.smallestPowerCoversMax);assert.deepEqual(record,read("support-45-r-below-73.json"));console.log("E1052_SUPPORT45_RESIDUAL_STRICT_UPPER",record.rUpperStrict,"prefixes",stats.distinct,"new",added.length);

module.exports={firstAtCap:raiseBand,sparseOrbit,scalar,quadratic,gcd,record,named,universe};
