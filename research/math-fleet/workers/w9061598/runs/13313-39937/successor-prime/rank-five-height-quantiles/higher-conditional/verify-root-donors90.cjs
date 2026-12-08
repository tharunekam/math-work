"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {fixedPolynomial,variablePolynomial}=require("./two-affine.cjs");
const {binaryAffine}=require("./binary-affine.cjs");
const {boundedTipValuations}=require("./tip-valuations.cjs");
const {charges}=require("./two-spare-rows.cjs");
const {smooth}=require("./semiprime.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
function verify(){
 const row=read("lower-r63-0-199.json")[133],lo=13014351736390810625n,hi=13025329169793660929n;
 const tipMin=BigInt(row.tips[0]),cut=(1n<<90n)-1n,old=(1n<<78n)-1n;
 assert(2n*tipMin*old>cut&&lo*lo>cut);
 const roots=[],sup=[...row.tips.map(q=>[BigInt(q),1]),[13313n,90],[39937n,90],[1238926361552897n,90]];
 for(const [a,c,direct]of [[1n,0n,true],[4n,1n,false]]){
  const max=(cut+1n)/(a*lo-c);
  function combinations(i,n){
   if(i<sup.length){const [p,limit]=sup[i];for(let h=0,m=n;h<=limit&&m<=max;h++,m*=p)combinations(i+1,m);return;}
   for(let z=2n*n;z<=max;z*=2n){
    const aa=z*a,cc=z*c+1n;
    if(aa*lo-cc>=cut||aa*hi-cc<old||(aa*lo-cc)%3n!==1n)continue;
    roots.push({a:Number(aa),c:Number(cc),direct});
   }
  }
  combinations(0,1n);
 }
 roots.sort((u,v)=>BigInt(u.a)*lo-BigInt(u.c)<BigInt(v.a)*lo-BigInt(v.c)?-1:1);
 assert.equal(roots.length,50);
 assert.deepEqual(roots.filter(x=>(x.a-x.c)%16===1),[{a:26626,c:1,direct:true}]);
 const queries=new Map(),donors=new Map(),cache={};
 for(const n of [13313,39937])cache[n]=smooth(((BigInt(n)**64n+1n)/2n)/(3n*(4n*lo-1n)));
 function bin(sh){
  const key=JSON.stringify(sh);if(!queries.has(key))queries.set(key,binaryAffine(row.tips,sh,63,64,0,16,[lo,hi]));
  return key;
 }
 function donor(a,c,free,optional){
  const key=[a,c,free,optional].join(",");
  if(!donors.has(key)){
   if(optional){
    const p=BigInt(a),u=BigInt(free);let v=0n,derivative=2n*p*u-p-u*BigInt(c);
    while(!(derivative&1n)){derivative>>=1n;v++;}
    assert.equal((1024n*p*u)%(1n<<(v+1n)),0n);assert((hi-1n)/1024n<(1n<<(118n-v)));
   }
   const fixed=[],variable=[];
   for(const base of [13313,39937])for(const where of optional?["none","first","second"]:["none"])
    fixed.push(fixedPolynomial(row.tips,a,c,free,where,lo,hi,base,cache[base]));
   for(const use of optional?[false,true]:[false])variable.push(...variablePolynomial(row.tips,a,c,free,use,lo,hi));
   assert([...fixed,...variable].every(x=>!x.kept.length));
   donors.set(key,{a,c,free,optional,fixed,variable});
  }
  return key;
 }
 const B=3329-989-charges(row.low).v,pure=boundedTipValuations(row.tips).map(x=>x.max),outputs=[];
 for(const {a,c,direct} of roots){if((a-c)%16===1)continue;
  let t=direct?a:a/4,v=0;while(!(t%2)){t/=2;v++;}
  const w=2+v,m=pure;
  assert(B-w-254>1523&&B-w-127-Math.max(...m)>1523&&B-w-127-1523>=128);
  assert(B-w-m[0]-m[1]>1523&&B-w-1523-Math.max(...m)>=128&&B-w-1523>254);
  const sh=[bin([]),bin([[4,1]]),bin([[a,c]])];if(direct)sh.push(bin([[4,1],[a,c]]));
  const dy=direct?[donor(a,c,4,true),donor(4,1,a,true)]:[donor(a,c,null,false)];
  outputs.push({a,c,direct,v,sh,dy});
 }
 assert([...queries.values()].every(x=>!x.kept.length));
 const actual={interval:[String(lo),String(hi)],B,pure,outputs,binary:Object.fromEntries(queries),donors:Object.fromEntries(donors)};
 assert.deepEqual(actual,read("root-donors90.json"));
 console.log("E1052_AFFINE_ROOT_DONORS",outputs.length,"excluded;",queries.size,"binary;",donors.size,"donor profiles");
}
if(require.main===module)verify();
module.exports={verify};
