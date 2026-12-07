
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const home=new URL("./borel-census/4096-penultimate-lifts/",import.meta.url);
const manifest=JSON.parse(readFileSync(new URL("audit.json",home),"utf8"));
const shards=manifest.shards.map(({name,sha256})=>{const s=readFileSync(new URL(name,home));if(createHash("sha256").update(s).digest("hex")!==sha256)throw Error("SHA-256 mismatch: "+name);return JSON.parse(s);});
function boundedPositive(a,b,c,d,l,r,limit){
 let score=0,firstL=false,lastL=-1;
 while(a!==1||b!==0||c!==0||d!==1){let k;
  if(b>=a&&d>=c){k=Math.min(a?Math.floor(b/a):Infinity,c?Math.floor(d/c):Infinity);b-=a*k;d-=c*k;score+=k;firstL=false;}
  else if(a>=b&&c>=d){k=Math.min(b?Math.floor(a/b):Infinity,d?Math.floor(c/d):Infinity);a-=b*k;c-=d*k;score+=k+2;firstL=true;}
  else throw Error("bad positive word");
  if(k<1||!Number.isFinite(k))throw Error("bad run");
  if(lastL===-1)lastL=firstL?1:0;
  if(score>limit+2)return limit+1;
 }
 if(lastL===-1)return l===r?0:1;
 return score+l*(firstL?-1:1)+r*(lastL?-1:1);
}
function boundedLength(a,b,c,d,limit){
 for(let l=0;l<2;l++){for(let r=0;r<2;r++){if(a>=0&&b>=0&&c>=0&&d>=0)return boundedPositive(a,b,c,d,l,r,limit);
  if(a<=0&&b<=0&&c<=0&&d<=0)return boundedPositive(-a,-b,-c,-d,l,r,limit);
  [a,b,c,d]=[b,-a,d,-c];}
  [a,b,c,d]=[-c,-d,a,b];}
 throw Error("no positive orientation");
}
function auditPenultimate(shards, expected=null) {
 const histogram={},profiles={},sources=new Set(),targets=new Set(),anchors=new Set();let tested=0,accepted=0,transport=0;
 function det(A){return BigInt(A[0])*BigInt(A[3])-BigInt(A[1])*BigInt(A[2]);}
 function mod(x,n){return (x%n+n)%n;}
 for(const [id,shard] of shards.entries()){
  if(shard.lane!==id||shard.total!==8)throw Error("lane identity");
  for(const block of shard.rows){
   if(anchors.has(block.key)||block.cut!==59)throw Error("duplicate anchor or wrong cutoff");anchors.add(block.key);
   tested+=block.examinedBoundedMatrices;accepted+=block.acceptedIntegralAnchors;transport+=block.testedTransportedWords;
   for(const {source,lifts} of block.fibers){
    const key=source.join(",");if(sources.has(key)||lifts.length!==8)throw Error("fiber cardinality");sources.add(key);
    const profile=lifts.map(r=>r.height).sort((a,b)=>a-b).join(",");profiles[profile]=(profiles[profile]??0)+1;
    for(const {matrix,height,integralWitness:W} of lifts){
     if(matrix.length!==4||W.length!==4||matrix.some(v=>!Number.isInteger(v)||v<0||v>=4096)||W.some(v=>!Number.isSafeInteger(v)))throw Error("coordinate range");
     if(det(W)!==1n||matrix.some((v,i)=>mod(W[i],4096)!==v||v%2048!==source[i]))throw Error("signed SL2 witness mismatch");
     const signed=W[2]===0&&W[0]===-1&&W[3]===-1?Math.abs(W[1])+2:boundedLength(...W,59);
     if(signed!==height||height<53||height>59||height%2!==1)throw Error("geodesic witness length");
     const target=matrix.join(",");if(targets.has(target))throw Error("repeated physical target");targets.add(target);
     histogram[height]=(histogram[height]??0)+1;
    }
   }
  }
 }
 if(expected){const wanted=new Set(expected.map(x=>x.join(",")));if(wanted.size!==sources.size||[...sources].some(k=>!wanted.has(k)))throw Error("source support mismatch");}
 if(anchors.size!==39||sources.size!==214||targets.size!==1712||histogram[53]!==1230||histogram[55]!==278||histogram[57]!==204)throw Error("unexpected totals"); 
 return {modulus:4096,base:2048,baseHeight:53,baseCard:sources.size,count:targets.size,counts:histogram,profiles,normalizedAnchorMatrices:tested,acceptedIntegralAnchors:accepted,transports:transport};
}
const report=auditPenultimate(shards);for(const key of Object.keys(report)){if(JSON.stringify(report[key])!==JSON.stringify(manifest[key])) throw Error("physical audit disagrees at "+key);}
console.log(JSON.stringify(report,null,2));
