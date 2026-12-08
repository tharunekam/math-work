"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function siblingProducts(group,characters){
 const mark=new Set(characters.map(String)),left=new Set(),right=new Set();
 let subsets=0,leftOccurrences=0,rightOccurrences=0,screenedRight=0,intervals=0;
 for(const {names,options} of group){
  if(!options.length)continue;
  let tips=[31n,223n,607n];
  for(const n of names){const q=BigInt(n);tips=tips.filter(x=>(q+1n)%x!==0n);tips.push(q);}
  const pos=new Set(),neg=new Set();
  for(const q of options){const j=Number((BigInt(q.j)-1n)&63n),m=Number((BigInt(q.j2)-1n)&63n);pos.add(j);pos.add(m);neg.add((j*m)&63);intervals++;}
  const posok=Array.from({length:64},(_,r)=>[...pos].some(x=>(x*r&63)===1));
  const negok=Array.from({length:64},(_,r)=>[...neg].some(x=>(x*r&63)===1));
  const D=[1n],covered=[false];for(const t of tips){const n=D.length,tmark=mark.has(String(t));for(let k=0;k<n;k++){D.push(D[k]*t);covered.push(covered[k]||tmark);}}
  for(const [k,d] of D.entries()){subsets++;const r=Number(d&63n);if(posok[r]){left.add(String(d));leftOccurrences++;}if(negok[r]){left.add(String(-d));leftOccurrences++;}
   if(r===1){rightOccurrences++;if(covered[k])screenedRight++;else right.add(String(d));}}
 }
 return {subsets,leftOccurrences,rightOccurrences,screenedRight,intervals,left:[...left],openRight:[...right]};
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

const dir=__dirname,pair=path.resolve(dir,".."),base=path.resolve(pair,"../../.."),read=(d,n)=>JSON.parse(fs.readFileSync(path.join(d,n),"utf8")),collect=(d,re)=>fs.readdirSync(d).filter(x=>re.test(x)).sort().flatMap(n=>read(d,n));
const seeds=collect(path.join(base,"input-rows"),/^rows-\d+\.json$/),profiles=collect(pair,/^profiles-\d+\.json$/);
const chars=read(dir,"characters.json"),layers=[13313,39937].map(makeFixedCompanion);
for(let i=0;i<profiles.length;i+=18){const sample=profiles.slice(i,i+18).map(z=>({names:seeds[z.parent],options:z.options.filter(x=>x.kind==="sibling")}));const v=siblingProducts(sample,chars),records=layers.map(x=>x.verify(v.left,v.openRight));
 const ans={offset:i,origins:sample.length,intervals:v.intervals,subsets:v.subsets,leftOccurrences:v.leftOccurrences,rightOccurrences:v.rightOccurrences,screenedRight:v.screenedRight,records};
 assert.deepEqual(ans,read(dir,"companion-"+String(i).padStart(4,"0")+".json"));}
console.log("Checked every fixed companion for paired siblings");
