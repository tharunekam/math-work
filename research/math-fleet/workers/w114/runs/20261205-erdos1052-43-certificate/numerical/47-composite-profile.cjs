"use strict";
const lib=require("./high_horizon.cjs"),{Reader}=require("./47-replay.cjs");
const small=[];for(let p=3;p<=499;p+=2)if(small.every(q=>p%q!==0))small.push(p);
const prim=small.reduce((a,p)=>a*BigInt(p),1n),bound=1n<<128n;
const names=["small_gcd_composite","cheap_possible_prime","fermat2_composite","fermat3_composite","passes_2_3","trivial_composite"];
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function power(a,e,q){let x=1n;while(e){if(e&1n)x=x*a%q;e>>=1n;a=a*a%q;}return x;}
function classify(q){
  if(q<=1n)return 5;
  if(q>499n&&gcd(q,prim)>1n)return 0;
  if(q>=bound||(q>499n&&q<=249001n))return 1;
  if(q>2n&&power(2n,q-1n,q)!==1n)return 2;
  if(q>3n&&power(3n,q-1n,q)!==1n)return 3;
  return 4;
}
function fullProfile(packet,maxNodes=Infinity){
 const reader=new Reader(packet),items=new Map(),stage={},ops=new Array(6).fill(0),size={};
 const stack=[{st:{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},par:null}];
 let visited=0;
 const record=(q,site)=>{
  let t=items.get(q);if(!t){t={k:classify(q),n:0,bits:q.toString(2).length};items.set(q,t);}
  ++t.n;++ops[t.k];
  if(!stage[site])stage[site]=new Array(6).fill(0);++stage[site][t.k];
  return t.k===0||t.k===2||t.k===3||t.k===5;
 };
 while(stack.length&&visited<maxNodes){
  const {st,par}=stack.pop(),pos=reader.position(),literal=pos.next===pos.index&&(reader.sparse[pos.byte]%4===3);
  const w=reader.step(st,par);++visited;if(w.terminal)continue;
  const z=BigInt(w.z),H=BigInt(w.H),b=BigInt(st.b),S=BigInt(w.scale),need=2n*S,floor=(need+H-2n)/(H-1n);
  const prices=[w.rate,...w.costs].map(BigInt),subsets=[{p:1n,a:0n,n:0}];
  const top=(H+1n)/2n;
  for(let i=0;i<st.X.length;++i){const f=BigInt(st.X[i]),len=subsets.length;
    for(let j=0;j<len;++j){const s=subsets[j],v=s.p*f;if(v<=top)subsets.push({p:v,a:s.a+prices[i+1],n:s.n+1});}}
  for(const s of subsets){
   for(let j=0,v=s.p*2n;j<=st.c&&v<=H+1n;++j,v*=3n){
    const c=BigInt(j),budget=s.a+c*prices[0],base=BigInt(j+s.n)*floor;
    let seek=!literal&&(j+s.n>0),check=j+s.n>0;
    for(let k=1,t=v;t<=H+1n;++k,t*=2n){
      const q=t-1n;
      if(q>b&&q<z&&q!==23n&&q!==137n&&q!==547n){
        const composite=record(q,"children");
        if(st.c>0&&composite)record(q,"checked_positive_edges");
      }
      if(q<z)continue;
      if(seek){
        if(need<=base*(q-1n))seek=false;
        else if(!record(q,"recover_prices"))seek=false;
      }
      if(check){
        if(need<=budget*(q-1n))check=false;
        else record(q,"checked_charge");
      }
      if(!seek&&!check)break;
    }
   }
   for(let j=1,v=6n*s.p;j<=st.c+1&&v<=H+1n;++j,v*=3n){
     const q=v-1n;if(q>b&&(q&2097151n)===1n)record(q,"checked_residue");
   }
  }
  if(st.c)for(let k=0;k<w.e;++k){const q=(1n<<BigInt(k))-1n;if(q>=z&&q!==23n&&q!==137n&&q!==547n)record(q,"checked_mersenne");}
  for(let i=w.children.length-1;i>=0;i--)stack.push({st:w.children[i],par:w.z});
 }
 const stats={};const topks=[100,1000,10000];
 function summarize(entries){
   const arr=entries.map(([q,x])=>({q:q.toString(),n:x.n,k:x.k,bits:x.bits,
    weight:x.n*x.bits*(x.k===2?1:x.k===3||x.k===4?2:0)})).sort((a,b)=>b.n-a.n);
   const total=arr.reduce((n,v)=>n+v.n,0),weights=arr.reduce((n,v)=>n+v.weight,0);
   const sizes={};
   for(const t of arr){const bucket=[10,16,20,24,32,40,48,64,80,128].find(k=>t.bits<=k)??256;
    const s=sizes[bucket]??=[0,0];++s[0];s[1]+=t.n;}
   return {unique:arr.length,calls:total,bit_weight:weights,size_bins_unique_calls:sizes,
     top_shares:topks.map(k=>total?arr.slice(0,k).reduce((n,v)=>n+v.n,0)/total:0),top:arr.slice(0,12)};
 }
 const many=[...items.entries()];stats.all=summarize(many);
 for(let k=0;k<names.length;k++)stats[names[k]]=summarize(many.filter(([q,x])=>x.k===k));
 stats.modular=summarize(many.filter(([q,x])=>[2,3,4].includes(x.k)));
 return {report:{visits:visited,complete:stack.length===0,stage_order:names,stages:stage,counts:ops,stats},items};
}
module.exports={fullProfile};
