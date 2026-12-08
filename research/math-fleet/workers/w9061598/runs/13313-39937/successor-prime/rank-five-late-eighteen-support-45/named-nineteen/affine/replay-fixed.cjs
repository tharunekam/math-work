"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const dir=__dirname,base=path.resolve(dir,"../../.."),{rows}=require("./replay-words.cjs"),chars=fs.readFileSync(path.join(base,"rank-five-19-boundaries/tight/symbolic-20/tips.txt"),"utf8").trim().split(/\s+/).filter(x=>BigInt(x)%4n===3n);
function enumerateFixedProducts(rows,characters){
 const choices=new Set(characters.map(String)),left=new Set(),openRight=new Set(),right=new Set();
 let subsets=0,leftOccurrences=0,rightOccurrences=0,screenedRight=0;
 for(const row of rows){let tips=[31n,223n,607n];for(const x of row.names){const q=BigInt(x);tips=tips.filter(t=>(q+1n)%t!==0n);tips.push(q);}
  const arr=[1n],covered=[false];for(const q of tips){const n=arr.length,isCharacter=choices.has(String(q));for(let k=0;k<n;k++){arr.push(arr[k]*q);covered.push(covered[k]||isCharacter);}}
  const residues=new Set(row.forms.map(x=>Number(BigInt(x.j)%64n)));const eligible=Array.from({length:64},(_,i)=>[...residues].some(j=>((j+63)*i)%64===1));
  for(const [k,d] of arr.entries()){subsets++;const u=Number(d%64n);if(eligible[u]){leftOccurrences++;left.add(String(d));}if(u===1){rightOccurrences++;if(covered[k]){screenedRight++;continue;}openRight.add(String(d));}}
 }
 return {subsets,leftOccurrences,rightOccurrences,screenedRight,left:[...left],openRight:[...openRight]};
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
const layers=[13313,39937].map(makeFixedCompanion);for(let i=0;i<rows.length;i+=55){const part=rows.slice(i,i+55),v=enumerateFixedProducts(part,chars),records=layers.map(x=>x.verify(v.left,v.openRight));const z={offset:i,rows:part.length,subsets:v.subsets,leftOccurrences:v.leftOccurrences,rightOccurrences:v.rightOccurrences,screenedRight:v.screenedRight,records};assert.deepEqual(z,JSON.parse(fs.readFileSync(path.join(dir,"fixed-"+String(i).padStart(5,"0")+".json"))));}console.log("Both fixed companion layers verified");
