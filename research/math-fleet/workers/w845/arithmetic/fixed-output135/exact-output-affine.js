"use strict";
const {signRows,product}=require("./frozen-raw-search");

// The original factors are fully signed through B. Below 2(B+1) an omitted
// sign may occur at most once in any monomial. Exact prescribed outputs turn
// the remaining equations into a small signed linear system.
function exactBridge(words,B,target,stop,cap,emit) {
  const H=target.length-1;
  if(B>=stop||stop>H||H>=2*(B+1))throw Error("invalid affine interval");
  const a=signRows(words,B),p=product(a,H),r=p.map((v,i)=>v-target[i]);
  if(r.slice(0,B+1).some(v=>v))throw Error("input does not match the target");
  const q=a.map((_,k)=>product(a,H-B-1,k));
  const active=Array.from({length:H+1},(_,n)=>
    Array.from({length:9},(_,i)=>i).filter(k=>n%(k+1)===0));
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
  const path=[];
  let visits=0,complete=true,leaves=0;
  function dfs(d) {
    if(++visits>cap){complete=false;return;}
    const opts=choice[d][(r[d]+active[d].length)/2];if(!opts)return;
    for(const {mask,delta}of opts){
      let possible=true;
      for(let n=d+1;n<=H;++n)if(Math.abs(r[n]+delta[n-d])>mass[d+1][n]){
        possible=false;break;
      }
      if(!possible)continue;
      path[d]=mask;
      if(d===stop){
        if(emit){
          const w=words.map((s,i)=>s.slice(0,Math.floor(B/(i+1))));
          for(let n=B+1;n<=d;++n)for(let i=0;i<active[n].length;++i)
            w[active[n][i]]+=(path[n]>>i)&1?"-":"+";
          emit(w,leaves);
        }
        ++leaves;continue;
      }
      for(let n=d+1;n<=H;++n)r[n]+=delta[n-d];
      dfs(d+1);
      for(let n=d+1;n<=H;++n)r[n]-=delta[n-d];
      if(!complete)return;
    }
  }
  dfs(B+1);return {visits,complete,leaves};
}
module.exports={exactBridge};
