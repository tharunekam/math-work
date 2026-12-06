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


// At weighted indices with only raw factors one and seven, keep the exact
// compatible seventh-row ghost prefixes. All calculations here are in F_M.
function seventhTree(N){
  const sites=[];
  for(let n=7;n<=N;n+=7)if([2,3,4,5,6,8,9].every(k=>n%k))sites.push(n/7);
  let root=new Map();const wanted=new Set(sites),last=sites.at(-1)||0,a=[1],u=[0];
  function visit(j,node){
    let drift=0;for(let k=1;k<j;k++)drift-=a[k]*u[j-k];
    for(const t of [1,-1]){
      const v=norm(drift+j*t);let next=node;
      if(wanted.has(j)){
        const c=(7*v)%M;
        if(!node.has(c))node.set(c,j===last?null:new Map());
        next=node.get(c);
      }
      a[j]=t;u[j]=v;if(j<last)visit(j+1,next);
    }
  }
  if(last)visit(1,root);return {sites,root};
}
function join(firsts,output,N,{limit=1000000}={}) {
  const B=output.length-1,p=Array(N+1).fill(0);p[0]=1;
  for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)p[n]^=p[n-k];
  const T=seventhTree(N),sites=new Set(T.sites.map(j=>7*j));
  const before=T.sites.filter(j=>7*j<=B),hg=ghost(output,M);
  const packed=output.slice(1).map(v=>v===1?"+":v===-1?"-":"0").join("");
  const initial=new Map();
  for(const word of firsts) {
    const g=ghost([1,...Array.from(word,value)],M);
    let node=T.root,ok=true;
    for(const j of before){const key=norm(hg[7*j]-g[7*j]);if(!node.has(key)){ok=false;break;}node=node.get(key);}
    if(!ok)continue;
    if(!initial.has(node))initial.set(node,{f:[],c:[packed],node});
    initial.get(node).f.push(word);
  }
  let groups=[...initial.values()];const stages=[];
  for(let n=B+1;n<=N;n++){
    const seventh=sites.has(n);
    if(!seventh&&[2,3,5,7].some(k=>n%k===0))continue;
    const next=[],cache=new Map(),patterns=new Map();
    let visits=0,fs=0,cs=0,pairs=0;
    for(const group of groups){
      const byOutput=new Map(),desired=new Map(),byFirst=new Map();
      for(const word of group.c)alternatives(word,n,true,p,(v,tail)=>{
        if(!byOutput.has(v))byOutput.set(v,[]);byOutput.get(v).push(word+tail);
      },cache,B);
      for(const [c,words]of byOutput){
        if(!seventh){desired.set(c,[{c:words,node:group.node}]);continue;}
        for(const [d,node]of group.node){const f=norm(c-d);
          if(!desired.has(f))desired.set(f,[]);desired.get(f).push({c:words,node});
        }
      }
      for(const word of group.f)alternatives(word,n,false,p,(v,tail)=>{
        visits++;if(!byFirst.has(v))byFirst.set(v,[]);byFirst.get(v).push(word+tail);
      },cache,B,desired,patterns);
      for(const [v,f]of byFirst)for(const {c,node}of desired.get(v)){
        next.push({f,c,node});fs+=f.length;cs+=c.length;pairs+=f.length*c.length;
      }
      if(fs>limit||cs>limit||next.length>limit)return {B,N,complete:false,cappedAt:n,partialCounts:[fs,cs,pairs],stages};
    }
    stages.push({n,filter:seventh?7:1,visits,classes:next.length,firstRows:fs,outputs:cs,pairs});
    groups=next;if(!groups.length)break;
  }
  const common=groups.length?(()=>{let s=groups[0].c[0];for(const g of groups)for(const t of g.c){let j=0;while(j<s.length&&s[j]===t[j])j++;s=s.slice(0,j);}return s;})():null;
  return {B,N,complete:true,stages,common,examples:groups.slice(0,3).map(g=>({first:g.f[0],output:g.c[0]}))};
}
module.exports={seventhTree,join};