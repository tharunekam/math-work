"use strict";
const {signRows,product}=require("./frozen-raw-search");

// The original factors are fully signed through B. Below 2(B+1) an omitted
// sign may occur at most once in any monomial. Exact prescribed outputs turn
// the remaining equations into a small signed linear system.
function exactBridge(words,B,target,stop,cap,emit,options={}) {
  const H=target.length-1;
  if(B>=stop||stop>H||H>=2*(B+1))throw Error("invalid affine interval");
  const a=signRows(words,B);
  if(options.first){
    if(options.first.length<B||options.first.slice(0,B)!==words[0].slice(0,B))throw Error("inconsistent fixed first row");
    a[0]=[1,...Array.from(options.first.slice(0,H),c=>c==="+"?1:-1)];
  }
  const p=product(a,H),r=p.map((v,i)=>v-target[i]);
  if(r.slice(0,B+1).some(v=>v))throw Error("input does not match the target");
  if(options.flat&&target.slice(B+1).some(v=>v))throw Error("flat-tail target must be zero after B");
  const q=a.map((_,k)=>product(a,H-B-1,k));
  const active=Array.from({length:H+1},(_,n)=>
    Array.from({length:9},(_,i)=>i).filter(k=>(!options.first||k>0||n>options.first.length)&&n%(k+1)===0));
  const choice=Array(H+1), mass=Array.from({length:H+2},()=>new Int32Array(H+1));
  for(let d=H;d>B;--d){
    const ks=active[d];
    for(let n=d;n<=H;++n){
      mass[d][n]=mass[d+1][n];
      for(const k of ks)mass[d][n]+=Math.abs(q[k][n-d]);
    }
    const byNeg=Array.from({length:ks.length+1},()=>[]);
    for(let mask=0;mask<2**ks.length;++mask){
      const delta=new Int32Array(H-d+1);let neg=0;
      for(let i=0;i<ks.length;++i){
        const s=(mask>>i)&1?-1:1;if(s<0)++neg;
        for(let n=d;n<=H;++n)delta[n-d]+=s*q[ks[i]][n-d];
      }
      byNeg[neg].push({mask,delta});
    }
    choice[d]=byNeg;
  }
  const {maxLeaves=Infinity,prefer=null,flat=false}=options;
  const allowance=new Uint8Array(H+1);
  if(flat){allowance[0]=1;for(let k=1;k<=9;++k)for(let n=k;n<=H;++n)allowance[n]^=allowance[n-k];}
  if(options.freeSites){
    for(const n of options.freeSites){
      if(n<=B||n>H||target[n]!==0)throw Error("invalid partially free output site");
      allowance[n]=1;
    }
  }
  if(prefer){
    for(let d=B+1;d<=H;++d){
      const ks=active[d];let wanted=0;
      for(let i=0;i<ks.length;++i)if(prefer[ks[i]][d/(ks[i]+1)-1]==="-")wanted|=1<<i;
      const distance=m=>{let v=m^wanted,n=0;while(v){v&=v-1;++n;}return n;};
      for(const a of choice[d])a.sort((x,y)=>distance(x.mask)-distance(y.mask)||x.mask-y.mask);
    }
  }
  const path=[];
  let visits=0,complete=true,leaves=0,reason=null;
  function dfs(d) {
    if(++visits>cap){complete=false;reason="visits";return;}
    const twice=r[d]+active[d].length;
    const opts=allowance[d] ? [...(choice[d][(twice-1)/2]||[]),...(choice[d][(twice+1)/2]||[])] : choice[d][twice/2];
    if(!opts)return;
    for(const {mask,delta}of opts){
      let possible=true;
      for(let n=d+1;n<=H;++n)if(Math.abs(r[n]+delta[n-d])>mass[d+1][n]+allowance[n]){
        possible=false;break;
      }
      if(!possible)continue;
      path[d]=mask;
      if(d===stop){
        if(emit){
          const w=words.map((s,i)=>s.slice(0,Math.floor(B/(i+1))));
          if(options.first)w[0]=options.first.slice(0,d);
          for(let n=B+1;n<=d;++n)for(let i=0;i<active[n].length;++i)
            w[active[n][i]]+=(path[n]>>i)&1?"-":"+";
          emit(w,leaves);
        }
        ++leaves;
        if(leaves>=maxLeaves){complete=false;reason="leaves";return;}
        continue;
      }
      for(let n=d+1;n<=H;++n)r[n]+=delta[n-d];
      dfs(d+1);
      for(let n=d+1;n<=H;++n)r[n]-=delta[n-d];
      if(!complete)return;
    }
  }
  dfs(B+1);return {visits,complete,leaves,reason};
}
module.exports={exactBridge};
