"use strict";const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const dir=__dirname,root=path.resolve(dir,".."),get=p=>JSON.parse(fs.readFileSync(path.join(dir,p))),{inputs}=require("./replay.cjs");const src=fs.readFileSync(path.join(root,"wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0].replace("const rFloor=1n<<48n","const rFloor=1n<<52n");const model=Function(src+";return makeWideTail")()({rank:5,minRRoot:2**56});
function nextWithSupport(row,prior,model) {
 if(prior.decision==="excluded"||prior.decision==="overabundant")return {index:prior.index,decision:prior.decision};
 const n=row.map(BigInt),fixed=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],powers=[2n**3328n,fixed[0]**64n,fixed[1]**64n,fixed[2]**8n,fixed[3]**2n,2n**104n];
 let A=4194304n,B=4196191n;for(const x of powers){A*=x+1n;B*=x}
 let rawA=4194304n,rawB=4196191n,tips=[31n,223n,607n];
 for(const q of n){A*=q+1n;B*=q;rawA*=q+1n;rawB*=q;tips=tips.filter(x=>(q+1n)%x!==0n);tips.push(q)}
 if(B<=A||rawB<=rawA)throw Error('unsupported deficit');
 const u=14n*B/(B-A)+1n,c=prior.cut&&BigInt(prior.cut)<u?BigInt(prior.cut):u;
 const first=n.at(-1)+1n,qmin=first>2n**56n?first:2n**56n,rmin=2n**52n+1n,stride=39936n,res=13313n,byForm=[];
 let named=[],sources=[];
 if(prior.decision==="enumerated"){named=prior.named.filter(x=>BigInt(x)<c);sources=prior.forms;}
 else{
  if(prior.decision!=="open range"||c>=2n*13313n**6n-1n||c>=2n**85n||c>=rmin*rmin-1n)throw Error('unjustified finite candidate model');
  named=model.candidates(n,first,c-1n).filter(x=>rawA*(x+1n)<rawB*x).map(String);
  const maxJ=c/rmin;let odds=[1n];for(const m of fixed){const snap=odds.slice();for(const x of snap)for(let v=x*m;v<=maxJ;v*=m)odds.push(v);}
  for(const q of tips){const snap=odds.slice();for(const x of snap)if(x*q<=maxJ)odds.push(x*q)}
  const js=new Set();for(const x of odds)for(let j=2n*x;j<=maxJ;j*=2n)js.add(j);
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
  for(const j of [...js].sort((a,b)=>a<b?-1:a>b?1:0)){if(j%3n!==1n||gcd(j*res-1n,stride)!==1n)continue;
   let lo=(qmin+j)/j;if(lo<rmin)lo=rmin;const hi=c/j,l=(lo-res+stride-1n)/stride,h=(hi-res)/stride;
   if(lo<=hi&&l<=h)sources.push({j:String(j),firstK:String(l),lastK:String(h)});
  }
 }
 for(const z of sources){const j=BigInt(z.j),l=BigInt(z.firstK),orig=BigInt(z.lastK);if(c/j<res)continue;const top=(c/j-res)/stride,h=orig<top?orig:top;if(l>h)continue;
  const r0=res+stride*l,r1=res+stride*h;if(r0<rmin||j*r0-1n<qmin||j*r1-1n>=c)throw Error('symbolic endpoint');
  byForm.push({j:String(j),firstK:String(l),lastK:String(h)});
 }
 return {index:prior.index,decision:named.length||byForm.length?"enumerated":"empty",finiteCut:String(u),cut:String(c),named,forms:byForm};
}
const raw=fs.readdirSync(dir).filter(x=>/^range-\d+\.json$/.test(x)).sort().flatMap(x=>get(x).records);
const result=raw.map((z,i)=>{assert.equal(z.index,i);return nextWithSupport(inputs[i].row,z,model)});
const changed=result.filter((z,i)=>z.finiteCut&&(!raw[i].cut||BigInt(z.finiteCut)<BigInt(raw[i].cut)));
assert.deepEqual(changed,get("finite-refinements.json"));const summary=get("finite-summary.json");
assert.equal(raw.length,3237);assert.equal(result.filter(z=>z.decision==="empty").length,16);assert.equal(result.filter(z=>z.decision==="excluded").length,52);
assert.equal(result.reduce((s,z)=>s+(z.named?.length||0),0),10925);
assert.equal(result.reduce((s,z)=>s+(z.forms?.length||0),0),3999);
assert.equal(result.filter(z=>z.decision==="enumerated").length,3169);
assert.equal(changed.length,summary.finiteTightenedOrRecovered);
module.exports={result,inputs};
