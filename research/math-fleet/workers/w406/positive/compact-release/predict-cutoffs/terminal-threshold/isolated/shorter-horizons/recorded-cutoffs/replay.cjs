"use strict";
const fs=require("node:fs"),path=require("node:path");
const [numerical,packet,cursors,source,originals,extra]=process.argv.slice(2);
const {DegreeReader}=require(path.join(path.resolve(numerical),"47-degree-replay.cjs"));
const read=new DegreeReader(fs.readFileSync(packet,"utf8"),JSON.parse(fs.readFileSync(cursors,"utf8")));
function verifyRecordedCutoffs(read,source,originals,added){
  const selected=new Map(originals), newly=new Map(added.map(r=>[r[0],r]));
  for(const [i,t] of added){if(selected.has(i))throw Error("Overlapping recorded rank");selected.set(i,t);}
  const table=name=>{
    const start=source.indexOf("private def "+name+" : Array ℕ := #[");
    if(start<0)throw Error("Missing coefficient table "+name);
    const body=source.slice(source.indexOf("#[",start)+2,source.indexOf("]",start));
    return body.split(",").map(s=>s.trim()).filter(Boolean).map(BigInt);
  };
  const bins=table("w47FactorBins"),a=table("w47BloomA"),b=table("w47BloomB"),prim=BigInt(source.match(/private def PRIM : ℕ :=\s*(\d+)/)[1]);
  const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r}return a;};
  const bit=(t,mod,q)=>{const k=q%mod;return Boolean((t[Number(k/128n)]>>(k%128n))&1n)};
  const pow=(base,exp,mod)=>{let r=1n;while(exp){if(exp&1n)r=r*base%mod;base=base*base%mod;exp>>=1n}return r;};
  const cache=new Map();let totalPred=0,directPred=0,droppedGroupEntries=0,droppedSorts=0,checkedRanks=0;
  function comp(q){
    if(cache.has(q))return cache.get(q);
    let r=false;
    if(q>13n&&[3n,5n,7n,11n,13n].some(d=>q%d===0n))r=true;
    else{
      const g=gcd(q,prim*bins[Number(q%251n)]);
      if(1n<g&&g<q)r=true;
      else if(q<=1n||g===q||bit(a,32611n,q)&&bit(b,32423n,q)){
        r=q<=1n||q>499n&&gcd(q,prim)!==1n||q<(1n<<128n)&&(q<=499n||q>249001n)&&(q>2n&&pow(2n,q-1n,q)!==1n||q>3n&&pow(3n,q-1n,q)!==1n);
      }
    }
    cache.set(q,r);return r;
  }
  function firstCuts(st,H,goal){
    const base=BigInt(st.b), xs=st.X.map(BigInt), q0=(p)=>{
      const v=2n*p,r=(base+1n+v)/v,lower=v*(1n<<BigInt(r.toString(2).length-1));
      return (lower<=base+1n?2n*lower:lower)-1n;
    };
    const initial=[];
    function subsets(i,p){if(i===xs.length){const q=q0(p);if(q<=H)initial.push(q);return}
      subsets(i+1,p);if(2n*p*xs[i]-1n<=H)subsets(i+1,p*xs[i]);
    }
    for(let j=0;j<=st.c;j++)subsets(0,3n**BigInt(j));
    initial.sort((a,b)=>a<b?-1:a>b?1:0);
    let i=0,j=0,look=0;const pending=[],qs=[],lookups=[];
    while(qs.length<goal&&(i<initial.length||j<pending.length)){
      const q=j===pending.length||(i<initial.length&&initial[i]<=pending[j])?initial[i++]:pending[j++];
      if(2n*q+1n<=H)pending.push(2n*q+1n);
      if(q!==23n&&q!==137n&&q!==547n){
        look++;if(!comp(q)){qs.push(q+1n);lookups.push(look);}
      }
    }
    return {qs,lookups,groups:initial.length};
  }
  const tags=[];for(let i=0;i<278368;i++)tags.push(read.symbol());
  if(read.bit!==727682)throw Error("Original fixed codebook did not end at bit 727682");
  read.bit=0;
  const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]];
  let nodes=0,addedTested=0,recordedTested=0,rejectedPrices=0;
  while(stack.length){const [st,parent]=stack.pop(),index=read.index,old=read.step(st,parent);nodes++;
    if(!old.terminal&&selected.has(index)){
      const t=selected.get(index),extra=newly.get(index);
      if(t!==tags[index])throw Error("Wrong Huffman symbol at "+index);
      const H=BigInt(old.H),d=extra?old.children.length:0,directRank=t<3?0:t-2;
      const z=t===0?BigInt(st.b)+1n:t===1?H:t===2?BigInt(parent):null;
      let out;
      if(d||directRank)out=firstCuts(st,H,Math.max(d,directRank));
      const chosen=z??out.qs[directRank-1]??H;
      if(chosen!==BigInt(old.z))throw Error("Original classifier cutoff mismatch at "+index);
      recordedTested++;
      if(extra){
        if(!out||extra[2]!==d||out.qs[d-1]!==BigInt(old.z))throw Error("Degree does not select original price");
        totalPred+=out.lookups.slice(0,d).reduce((a,b)=>a+b,0);
        directPred+=directRank?out.lookups[directRank-1]:0;
        rejectedPrices+=d;droppedSorts+=d-(directRank?1:0);
        droppedGroupEntries+=(d-(directRank?1:0))*out.groups;
        checkedRanks+=d;addedTested++;
      }
    }
    for(let k=old.children.length-1;k>=0;k--)stack.push([old.children[k],old.z]);
  }
  if(nodes!==369516||read.position().join()!=="727682,46351,278368,-1"||recordedTested!==selected.size||addedTested!==added.length)throw Error("Incomplete registered forest");
  return {original_states:nodes,original_end_cursor:read.position(),all_direct_cutoffs_verified:recordedTested,new_cutoffs_verified:addedTested,original_rejected_price_reconstructions_eliminated:rejectedPrices,original_cutoff_search_composite_test_calls:totalPred,new_direct_cutoff_composite_test_calls:directPred,eliminated_cutoff_composite_test_calls:totalPred-directPred,eliminated_group_sorts:droppedSorts,eliminated_initial_group_entries_sorted:droppedGroupEntries,distinct_original_classifier_inputs:cache.size,original_degree_prefixes_checked:checkedRanks};
}
const old=JSON.parse(fs.readFileSync(originals,"utf8")).selected;
const newRanks=JSON.parse(fs.readFileSync(extra,"utf8"));
process.stdout.write(JSON.stringify(verifyRecordedCutoffs(read,fs.readFileSync(source,"utf8"),old,newRanks),null,2)+"\n");
