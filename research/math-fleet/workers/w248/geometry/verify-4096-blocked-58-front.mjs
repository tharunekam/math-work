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

function baseMarkedSphereNeighborhood(physical,cap=5){
 const m=physical.n,rd=v=>(v%m+m)%m,enc=([a,b,c,d])=>((rd(a)*m+rd(b))*m+rd(c))*m+rd(d),dec=k=>{const d=k%m;k=(k-d)/m;const c=k%m;k=(k-c)/m;return [(k-k%m)/m,k%m,c,d];},nb=([a,b,c,d])=>[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c],[a+c,b+d,c,d],[a-c,b-d,c,d],[-c,-d,a,b],[c,d,-a,-b]];
 const heights=new Map();for(const [i,row] of physical.upper.entries())for(const v of row)heights.set(enc(v),physical.first+i);
 let layer=physical.upper[2].map(enc),seen=new Set(layer);const report=[];
 for(let dist=0;dist<=cap;dist++){const ranks={};for(const k of layer){const h=heights.get(k)??"at-most-50";ranks[h]=(ranks[h]??0)+1;}
  report.push({dist,shell:layer.length,ball:seen.size,byBaseHeight:ranks});if(dist===cap)break;
  const next=[];for(const k of layer)for(const v of nb(dec(k))){const id=enc(v);if(seen.has(id))continue;seen.add(id);next.push(id);}layer=next;}
 return report;
}
import {readFileSync} from "node:fs";
const dir=new URL("./borel-census/",import.meta.url),read=n=>JSON.parse(readFileSync(new URL(n,dir),"utf8"));
const stars=read("4096-bilateral-penultimate/physical-6032.json");
const a=read("4096-bilateral-penultimate/blocked-58-front.json"),R=(v,n)=>(v%n+n)%n;
const high=new Set(stars.filter(w=>w[4]===58).map(w=>w.slice(0,4).join(",")));
for(const {k,neighbors} of a.translationWitnesses){for(const sg of [1,-1])for(const e of [1,-1]){const key=[sg,sg*e*k,0,sg].map(v=>R(v,4096)).join(",");if(!high.delete(key))throw Error("wrong signed level 58 support");}
 for(const [i,{j,W}] of neighbors.entries()){if(j!==k+2*i-1||BigInt(W[0])*BigInt(W[3])-BigInt(W[1])*BigInt(W[2])!==1n||W.some((v,l)=>R(v,4096)!==[1,j,0,1][l])||boundedLength(...W,57)!==57)throw Error("wrong inward original witness");}
}
if(high.size)throw Error("incomplete true radius 58 support");
const actual=baseMarkedSphereNeighborhood(read("2048-exact-four-coordinate-upper-layers.json"),6);
if(JSON.stringify(a.baseDistanceReport)!==JSON.stringify(actual))throw Error("base bilateral ball mismatch");
console.log(JSON.stringify(actual,null,2));
