import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function checkCrown(guard,packet,duals){
 const assert=(p,m)=>{if(!p)throw Error(m)}, eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=13,at=(m,i)=>(m>>i)&1,list=m=>Array.from({length:d},(_,i)=>i).filter(i=>at(m,i)),range=Array.from({length:d},(_,i)=>i);
 const masks=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map(m=>+m[2]);
 const adjacent=(i,j)=>at(masks[i],j),ind=m=>list(m).every(i=>(masks[i]&m)===0);
 const independent=Array.from({length:8192},(_,k)=>k).filter(ind),maximal=independent.filter(m=>range.every(i=>at(m,i)||!ind(m|1<<i)));
 const base=range.map(i=>range.map(j=>+(i===j))).concat(maximal.map(m=>range.map(j=>2-5*at(m,j))),[[5,6],[5,8],[8,9]].map(([a,b])=>range.map(i=>+(i===a)-+(i===b))),[range.map(i=>i<5?-1:1)]);
 assert(eq(base,packet.base)&&eq(maximal,packet.independent_masks),"original initial cone");
 const pairs=Array.from({length:5},(_,i)=>i).flatMap(i=>range.filter(j=>i<j&&j<5&&!adjacent(i,j)).map(j=>[i,j]));assert(eq(pairs,packet.pairs),"original nonadjacent core pairs");
 const gadget=8191^31, left=[5,7,9,12].reduce((s,j)=>s+(1<<j),0),right=gadget^left;
 assert(ind(left)&&ind(right),"exterior bipartition");
 const easy=pairs.map(([a,b])=>{
   const core=(1<<a)|(1<<b),available=core|(gadget&~(masks[a]|masks[b])),outside=8191^available;
   assert(ind(core)&&!(masks[a]&(available&gadget))&&!(masks[b]&(available&gadget)),"core touches its gadget");
   return{core:[a,b],available,availableVertices:list(available),outside,outsideEdges:list(outside).flatMap(i=>list(outside).filter(j=>i<j&&adjacent(i,j)).map(j=>[i,j]))};
 });
 function rows(code){const R=base.slice(),extra=[];easy.forEach(({core,available},i)=>{const gain=range.map(k=>50*(+core.includes(k))-11);if(at(code,4-i)){R.push(range.map(j=>1-2*at(available,j)));extra.push(gain)}else R.push(gain.map(x=>-x))});return R.concat(extra)}
 function verifyDual(R,dual,wanted){
   const sum=range.map(()=>0n);for(const [j,q] of dual){const [n,t="1"]=q.split("/"),a=BigInt(n),b=BigInt(t);assert(a>=0n&&b>0n&&4n%b===0n&&R[j],"bad quarter-integer coefficient");for(const i of range)sum[i]+=a*(4n/b)*BigInt(R[j][i])}
   assert(sum.every((x,i)=>x===4n*BigInt(wanted[i])),"incorrect Farkas equality");
 }
 const explicit=[];for(const [k,item] of Object.entries(duals)){const c=+k,R=rows(c),I=item.isolates,S=I|item.side_a|item.side_b,es=list(S).flatMap(i=>list(S).filter(j=>i<j&&adjacent(i,j)).map(j=>[i,j]));assert(I===296&&item.side_a===16&&item.side_b===4&&eq(es,[[2,4]]),"bad induced crown");verifyDual(R,item.core_dual,range.map(i=>50*at(I,i)-11));verifyDual(R,item.support_dual,range.map(i=>2*at(S,i)-1));explicit.push(c)}
 assert(eq(explicit,[16,20,24,28]),"incorrect four strengthened cases");
 let excluded=[];for(const item of packet.proofs){const R=rows(item.cell),co=range.map(i=>BigInt(item.strict_multiplier)*BigInt(base[4][i]));assert(item.strict_row===4&&Number.isInteger(item.strict_multiplier)&&item.strict_multiplier>0&&!excluded.includes(item.cell),"wrong strict source");for(const term of item.nonnegative_rows){assert(eq(term.coefficients,R[term.index])&&Number.isInteger(term.multiplier)&&term.multiplier>0,"wrong exclusion row");for(const i of range)co[i]+=BigInt(term.multiplier)*BigInt(R[term.index][i])}assert(co.every(x=>x===0n),"invalid exclusion zero");excluded.push(item.cell)}
 const occupied=Array.from({length:32},(_,c)=>c).filter(c=>!excluded.includes(c));assert(eq(occupied,packet.remaining),"incomplete partition");
 const F3=range.slice(0,8).map(i=>range.slice(0,8).filter(j=>[3,4,5].includes((i-j+8)%8)).reduce((a,j)=>a+(1<<j),0)),img=[0,0,4,4,-1,3,7,2,5,1,6,6,2];let edgeCount=0;
 for(const i of range)for(const j of range){if(i<j&&i!==4&&j!==4&&adjacent(i,j)){++edgeCount;assert(at(F3[img[i]],img[j]),"invalid F3 homomorphism")}}
 assert(50-22===28&&49*50<2500&&2500-49*50===50,"incorrect strict margin");
 return{originalEdges:range.reduce((n,i)=>n+list(masks[i]).filter(j=>j>i).length,0),maximalIndependentSets:maximal.length,availableCrownPairs:easy,
  exteriorBipartition:[list(left),list(right)],strengthenedRootCases:explicit,rootDualCoordinateIdentities:2*13*explicit.length,
  exactStrictRow4Exclusions:excluded.sort((a,b)=>a-b),exclusionCoordinateIdentities:13*excluded.length,otherNumericalCells:occupied.filter(c=>!explicit.includes(c)),
  vertex4DeletedF3Map:img,vertex4DeletedTestedEdges:edgeCount,unorderedUpperBound:"49/2500",unorderedThresholdGap:"1/2500",orderedThresholdGap:"1/1250"};
}

const hash=s=>createHash("sha256").update(s).digest("hex");
function source(path,sha){const v=readFileSync(new URL(path,import.meta.url),"utf8");if(hash(v)!==sha)throw Error("registered bytes disagree: "+path);return v}
const guard=source("../c00-sharpness/C00PrimitiveGuard.lean","680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b");
const context=source("../../cells/H1Exclusions.json","37a93d4ab5809e98c63d881bb1904a0a364d9915aa7ba5c0502cb371439c4161");
const crowns=source("../../cells/strong-root-certificates.json","aef920f5861d1a407669edb8f22e15ea66659d035b9a26869f764b840a07bcd6");
console.log(JSON.stringify(checkCrown(guard,JSON.parse(context),JSON.parse(crowns)),null,2));
