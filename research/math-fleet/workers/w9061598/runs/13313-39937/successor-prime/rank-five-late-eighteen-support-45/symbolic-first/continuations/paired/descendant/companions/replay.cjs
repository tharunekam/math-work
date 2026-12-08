"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function descendantProducts(group,characters){
 const marked=new Set(characters.map(String)),left=new Set(),right=new Set();let subsets=0,intervals=0,leftOccurrences=0,rightOccurrences=0,screenedRight=0;
 for(const {names,options} of group){if(!options.length)continue;
  let tips=[31n,223n,607n];for(const x of names){const q=BigInt(x);tips=tips.filter(v=>(q+1n)%v!==0n);tips.push(q);}
  const eligible=Array.from({length:64},()=>new Set());
  for(const v of options){const d=BigInt(v.d),j=BigInt(v.j),q=Number((d*(j-1n)-1n)&63n);for(let u=1;u<64;u+=2)if((q*u&63)===1)eligible[u].add(d+1n);intervals++;}
  const D=[1n],covered=[false];for(const q of tips){const n=D.length,isMark=marked.has(String(q));for(let k=0;k<n;k++){D.push(D[k]*q);covered.push(covered[k]||isMark);}}
  for(const [i,q] of D.entries()){subsets++;const u=Number(q&63n);for(const c of eligible[u]){left.add(String(q*c));leftOccurrences++;}
   if(u===1){rightOccurrences++;if(covered[i])screenedRight++;else right.add(String(q));}}}
 return {subsets,intervals,leftOccurrences,rightOccurrences,screenedRight,left:[...left],openRight:[...right]};
}
function makeFixedCompanion(base){
 const N=(BigInt(base)**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),cap=(N/(1n<<57n)+1n)/2n,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 const ms=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],smooth=[];for(let p=1n;p<=cap;p*=ms[3])for(let f=p;f<=cap;f*=ms[2])for(let v=f;v<=cap;v*=ms[1])for(let u=v;u<=cap;u*=ms[0])smooth.push(u);smooth.sort((x,y)=>x<y?-1:x>y?1:0);
 const cache=new Map();function verify(left,rights){let product=1n,iterations=0;for(const z of left){const d=BigInt(z);product=(product*((N-2n*d-1n)%C))%C;}
  const residue=(product+C)%C,common=gcd(residue,C),hits=[],details=[];for(const s of rights){if(cache.has(s))continue;let n=0;const d=BigInt(s),limit=cap/d;for(const u of smooth){if(u>limit)break;const H=d*u;if(H<=1n)continue;const q=2n*H-1n;n++;if(N%q===0n)hits.push([s,String(u),String(q)]);}cache.set(s,n);iterations+=n;details.push([s,n]);}
  if(common!==1n||gcd(N-1n,C)!==1n||hits.length)throw Error('fixed companion obstruction '+JSON.stringify({common:String(common),hits}));
  return {base,smoothTerms:smooth.length,atOneGcd:String(gcd(N-1n,C)),leftCount:left.length,leftProduct:String(residue),leftGcd:String(common),uncoveredRightCount:rights.length,newRight:details.length,directDivisions:iterations,counts:details};}
 return {verify,cache};
}

const dir=__dirname,pair=path.resolve(dir,"../.."),base=path.resolve(pair,"../../.."),read=(d,n)=>JSON.parse(fs.readFileSync(path.join(d,n),"utf8")),collect=(d,re)=>fs.readdirSync(d).filter(x=>re.test(x)).sort().flatMap(n=>read(d,n));
const low=collect(path.join(base,"input-rows"),/^rows-\d+\.json$/),profiles=collect(pair,/^profiles-\d+\.json$/),chars=read(path.join(pair,"fixed"),"characters.json"),layers=[13313,39937].map(makeFixedCompanion);
for(let i=0;i<profiles.length;i+=24){const sample=profiles.slice(i,i+24).map(x=>({names:low[x.parent],options:x.options.filter(v=>v.kind==="descendant")}));const v=descendantProducts(sample,chars),records=layers.map(x=>x.verify(v.left,v.openRight)),obj={offset:i,origins:sample.length,intervals:v.intervals,subsets:v.subsets,leftOccurrences:v.leftOccurrences,rightOccurrences:v.rightOccurrences,screenedRight:v.screenedRight,records};
assert.deepEqual(obj,read(dir,"companion-"+String(i).padStart(4,"0")+".json"));}
console.log("Checked both fixed companions throughout every late descendant");