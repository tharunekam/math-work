"use strict";
const {ghost}=require("./output-ghost");
const M=1000003;
function norm(x){return (x%M+M)%M;}
const value=w=>w==="+"?1:w==="-"?-1:0;

function alternatives(word,n,isOutput,parity,consume,cache=null,baseLength=word.length,desired=null,patterns=null) {
  const B=word.length;
  if(n>=2*(B+1))throw Error("nonlinear interval");
  if(n>=2*(baseLength+1))throw Error("base must see all quadratic terms");
  const key=word.slice(0,baseLength);
  let data=cache?.get(key);
  if(!data || data.n!==n){
    const a=[1,...Array.from(key,value),...Array(n-baseLength).fill(0)];
    const inv=[1];
    for(let i=1;i<n-baseLength;i++){let v=0;for(let j=1;j<=i;j++)v-=a[j]*inv[i-j];inv.push(norm(v));}
    data={n,inv,baseline:ghost(a,M)[n]};cache?.set(key,data);
  }
  const inv=data.inv;
  let constant=data.baseline;
  for(let i=baseLength+1;i<=B;i++)constant+=n*value(word[i-1])*inv[n-i];
  if(desired && patterns) {
    const key=n+"/"+B+"/"+word.slice(0,n-B-1);
    let tab=patterns.get(key);
    if(!tab){
      tab=new Map();
      function enumerate(j,v,w){
        if(j>n){const t=norm(n*v);if(!tab.has(t))tab.set(t,[]);tab.get(t).push(w);return;}
        enumerate(j+1,v+inv[n-j],w+"+");enumerate(j+1,v-inv[n-j],w+"-");
      }
      enumerate(B+1,0,"");patterns.set(key,tab);
    }
    if(desired.size<tab.size){
      for(const target of desired.keys()){
        const suffixes=tab.get(norm(target-constant));
        if(suffixes)for(const suffix of suffixes)consume(target,suffix);
      }
    }else{
      for(const [v,suffixes] of tab){const t=norm(constant+v);
        if(desired.has(t))for(const suffix of suffixes)consume(t,suffix);
      }
    }
    return;
  }
  function tail(j,delta,s) {
    if(j>n){consume(norm(constant+n*delta),s);return;}
    if(isOutput && !parity[j])tail(j+1,delta,s+"0");
    else{tail(j+1,delta+inv[n-j],s+"+");tail(j+1,delta-inv[n-j],s+"-");}
  }
  tail(B+1,0,"");
}

// Keep the two lists in each class separate. Their Cartesian product is
// exactly the set of pairs whose preceding logarithmic coefficients agree.
function join(firsts,output,N,{limit=30000000,retain=4}={}) {
  const B=output.length-1;
  if(firsts.some(f=>f.length!==B)||output[0]!==1)throw Error("mismatched prefix");
  const parity=Array(N+1).fill(0);parity[0]=1;
  for(let k=1;k<=9;k++)for(let j=k;j<=N;j++)parity[j]^=parity[j-k];
  let groups=[{f:firsts,c:[output.slice(1).map(v=>v===1?"+":v===-1?"-":"0").join("")]}];
  const stages=[];
  for(let n=B+1;n<=N;n++) {
    if([2,3,5,7].some(k=>n%k===0))continue;
    const next=[],cache=new Map(),patterns=new Map();let visits=0,fs=0,cs=0,pairs=0;
    for(const group of groups) {
      const byOutput=new Map(),byFirst=new Map();
      for(const word of group.c)alternatives(word,n,true,parity,(v,tail)=>{
        visits++;if(!byOutput.has(v))byOutput.set(v,[]);byOutput.get(v).push(word+tail);
      },cache,B);
      for(const word of group.f)alternatives(word,n,false,parity,(v,tail)=>{
        visits++;if(!byOutput.has(v))return;
        if(!byFirst.has(v))byFirst.set(v,[]);byFirst.get(v).push(word+tail);
      },cache,B,byOutput,patterns);
      for(const [v,f]of byFirst){const c=byOutput.get(v);next.push({f,c});fs+=f.length;cs+=c.length;pairs+=f.length*c.length;}
      if(visits>limit)return {B,N,stages,cappedAt:n,complete:false,partialTransitions:visits};
    }
    stages.push({n,transitions:visits,classes:next.length,firstRows:fs,outputs:cs,pairs});
    groups=next;if(!groups.length)break;
  }
  return {B,N,stages,complete:true,consensus:groups.length?(()=>{let w=groups[0].c[0];for(const q of groups)for(const t of q.c){let i=0;while(i<w.length&&w[i]===t[i])i++;w=w.slice(0,i);}return w;})():null,examples:groups.slice(0,retain).map(({f,c})=>({first:f[0],output:c[0]}))};
}
module.exports={join,alternatives};