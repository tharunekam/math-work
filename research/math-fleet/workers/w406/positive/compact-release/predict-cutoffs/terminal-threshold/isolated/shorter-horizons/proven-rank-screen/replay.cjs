"use strict";
const fs=require("node:fs"),path=require("node:path"),{createRequire}=require("node:module"),{createHash}=require("node:crypto");
const [dir,packet,cursors,source,originals,extra]=process.argv.slice(2);
const mod=path.resolve(dir,"47-degree-replay.cjs"),old=fs.readFileSync(mod,"utf8");
if(createHash("sha256").update(old).digest("hex")!=="1dc06a71a686b4da3dedd57f8e8f75af1f24000f2cef66377b02678a4f9e1df2")throw Error("Original W114 reader hash differs");
const before="    return {z:asNat(z),H:asNat(H),e,scale:asNat(scale),rate:asNat(p[0]),costs:p.slice(1).map(asNat),children};",after="    if(this.inspect)this.inspect(st,parent,{tag,rows,eligible,literal,H,scale,z,floor,mode,twice});\n    return {z:asNat(z),H:asNat(H),e,scale:asNat(scale),rate:asNat(p[0]),costs:p.slice(1).map(asNat),children};";
if(old.split(before).length!==2)throw Error("Original W114 row handoff differs");
const loadOriginal=createRequire(mod),local={exports:{}};
new Function("module","require","Buffer",old.replace(before,after))(local,loadOriginal,Buffer);
const lib=loadOriginal("./high_horizon.cjs"),packetBytes=fs.readFileSync(packet,"utf8"),cursorMap=JSON.parse(fs.readFileSync(cursors,"utf8"));
const makeReader=()=>new local.exports.DegreeReader(packetBytes,cursorMap);
const oldRanks=JSON.parse(fs.readFileSync(originals,"utf8")).selected;
const additions=JSON.parse(fs.readFileSync(extra,"utf8")).slice(0,11276);
function compareCutoffPolicies(read,lib,pricesFor,oldRanks,extraRanks){
 const original=new Map(oldRanks),extra=new Map(extraRanks.map(r=>[r[0],r[1]]));
 const excluded=new Set([23n,137n,547n]);
 const exponent=z=>[2,3,5,7,13,17,19,31,61,89,107,127,521].find(e=>(1n<<BigInt(e))-1n>=z);
 const out={states:0,prices:0,original_direct:0,new_direct:0,default_rows:0,original_trials:0,new_trials:0,extra_table_savings:0,skipped_by_charge:0,forced_rows:0,old_candidates_verified:0,new_candidates_verified:0};
 read.inspect=(st,parent,v)=>{
   out.prices++;const id=read.index-1;
   if(original.has(id)){if(original.get(id)!==v.tag)throw Error("Bad original recorded rank");out.original_direct++;return}
   if(st.c||v.literal)throw Error("Unregistered literal/positive row");
   const D=BigInt(st.D),gap=v.twice-D,upper=2n*v.twice/gap+1n;
   const candidates=v.eligible.slice(0,12).map(t=>t.q+1n);
   if(candidates.length<12)candidates.push(0n);
   const trials=[BigInt(st.b)+1n,...candidates];let lower=0;
   for(let k=1;k<trials.length;k++){const z=trials[k];
     if(!z||z>upper+1n)break;
     if((z&(z-1n))!==0n)lower=k;
   }
   const val=t=>t||v.H;
   const test=(z)=>{
     const paid=pricesFor(st,v.rows,z,v.H,v.scale,v.floor,v.mode);
     return lib.budget(st,v.twice,v.scale,z,v.H,exponent(z),paid);
   };
   let chosen=-1,j=0;for(;j<trials.length;j++){out.old_candidates_verified++;if(test(val(trials[j]))){chosen=j;break}}
   const actual=chosen<0?trials[0]:val(trials[chosen]);if(actual!==v.z)throw Error("Old price reproduction drift at "+id+": "+actual+" vs "+v.z);
   out.original_trials+=j+(chosen>=0?1:0);
   if(extra.has(id)){if(extra.get(id)!==v.tag)throw Error("New table symbol mismatch");out.new_direct++;out.extra_table_savings+=j+1;return;}
   out.default_rows++;if(lower)out.forced_rows++;out.skipped_by_charge+=lower;
   if(lower>(chosen<0?0:chosen))throw Error("A skipped price passed its original strict budget at "+id);
   let next=-1,k=lower;for(;k<trials.length;k++){out.new_candidates_verified++;if(test(val(trials[k]))){next=k;break}}
   const newZ=next<0?trials[0]:val(trials[next]);
   if(newZ!==v.z)throw Error("Guided search changed original cutoff "+id);
   out.new_trials+=k-lower+(next>=0?1:0);
 };
 const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]];
 while(stack.length){const [st,p]=stack.pop(),w=read.step(st,p);out.states++;for(let j=w.children.length-1;j>=0;j--)stack.push([w.children[j],w.z]);}
 out.end_cursor=read.position();
 if(out.states!==369516||out.prices!==278368||out.end_cursor.join()!=="727682,46351,278368,-1"||out.new_direct!==extraRanks.length||out.original_direct!==oldRanks.length)throw Error("Incomplete original forest");
 return out;
}
function measureRankScans(read,source,oldRanks,extra){
 const old=new Map(oldRanks), selected=new Map(extra.map(r=>[r[0],r[1]]));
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
  function firstCuts(st,H,goal,cap){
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
    let i=0,j=0,look=0,throughCap=0;const pending=[],qs=[],lookups=[];
    while(qs.length<goal&&(i<initial.length||j<pending.length)){
      const q=j===pending.length||(i<initial.length&&initial[i]<=pending[j])?initial[i++]:pending[j++];
      if(2n*q+1n<=H)pending.push(2n*q+1n);
      if(q!==23n&&q!==137n&&q!==547n){
        look++;if(q<=cap)throughCap++;if(!comp(q)){qs.push(q+1n);lookups.push(look);}
      }
    }
    return {qs,lookups,groups:initial.length,exhaustedLookups:look,throughCap};
  }

 const out={states:0,priced:0,original_direct:0,recorded_after:0,old_sorts:0,new_sorts:0,old_sorted_entries:0,new_sorted_entries:0,old_classify:0,new_classify:0,prefixes_verified:0,extra_lookahead_rows:0,unsafe:[],forced_rows:0,forced_ranks:0};
 read.inspect=(st,parent,v)=>{
   out.priced++;const i=read.index-1;
   if(old.has(i)){out.original_direct++;return}
   const d=v.eligible.filter(r=>r.q<v.z).length,t=selected.get(i),direct=t!==undefined;
   const cap=2n*v.twice/(v.twice-BigInt(st.D))+1n;
   const advance=!direct&&cap>BigInt(st.b),directRank=direct?(t<3?0:t-2):0;
   let need=direct?directRank:d;
   if(direct)out.recorded_after++;
   if(d>12)throw Error("Default source selects a higher rank");
   if(!d&&!need&&!advance)return;
   const s=firstCuts(st,v.H,Math.max(d,need,advance?12:0),advance?cap:0n);
   for(let p=0;p<d;p++){
     if(!s.qs[p]||!v.eligible[p]||s.qs[p]!==v.eligible[p].q+1n)throw Error("Actual prefix before original accepted cutoff differs at "+i);
     out.prefixes_verified++;
   }
   if(d&&s.qs[d-1]!==v.z)throw Error("Selected cutoff does not match source degree at "+i);
   if(advance){
     const k=s.qs.findIndex(z=>z>cap+1n);
     const look=k<0?12:k+1;
     need=Math.max(d,look);
     if(look>d)out.extra_lookahead_rows++;
     let forced=0;
     for(let p=0;p<s.qs.length;p++){const z=s.qs[p];if(z>cap+1n)break;if((z&(z-1n))!==0n)forced=p+1;}
     if(forced>d)out.unsafe.push([i,v.tag,d,forced]);
     if(forced>0)out.forced_rows++;
     out.forced_ranks+=forced;
   }
   out.old_sorts+=d;out.old_sorted_entries+=d*s.groups;
   out.old_classify+=s.lookups.slice(0,d).reduce((x,y)=>x+y,0);
   if(need){out.new_sorts++;out.new_sorted_entries+=s.groups;out.new_classify+=advance?Math.max(s.throughCap,d?s.lookups[d-1]:0):s.lookups[need-1]??s.exhaustedLookups;}
 };
 const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]];
 while(stack.length){const [st,parent]=stack.pop(),w=read.step(st,parent);out.states++;for(let j=w.children.length-1;j>=0;j--)stack.push([w.children[j],w.z]);}
 out.end_cursor=read.position();out.unique_classifier_inputs=cache.size;
 if(out.states!==369516||out.priced!==278368||out.end_cursor.join()!=="727682,46351,278368,-1")throw Error("Incomplete registered forest");
 return out;
}
const prices=compareCutoffPolicies(makeReader(),lib,local.exports.pricesFor,oldRanks,additions);
const scans=measureRankScans(makeReader(),fs.readFileSync(source,"utf8"),oldRanks,additions);
if(scans.unsafe.length||prices.skipped_by_charge!==scans.forced_ranks)throw Error("Actual classifier changed the selected cutoff");
console.log(JSON.stringify({prices,scans},null,2));
