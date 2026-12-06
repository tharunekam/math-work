function localProduct(rows,H,omit=-1){
 let a=new Int32Array(H+1);a[0]=1;for(let j=0;j<9;j++)if(j!==omit){let b=a.slice(),w=j+1,z=rows[j];for(let k=0;k<z.length&&(k+1)*w<=H;k++){let h=(k+1)*w,s=z[k]==="+"?1:-1;for(let i=h;i<=H;i++)b[i]+=s*a[i-h];}a=b;}return a;
}
function instantiate(r,d,tag,mask){let v=r.slice();for(let k=0;k<tag.length;k++)v[tag[k]]+=mask>>k&1?"+":"-";return v;}
function newEnsemble(cfg){
 let rng=cfg.seed|0;function uniform(){rng=(Math.imul(1664525,rng)+1013904223)>>>0;return (rng+.5)/4294967296;}
 const max=cfg.stop||68,B=cfg.width||800,empty=Array(9).fill(""),pc=localProduct(empty.map((_,j)=>"+".repeat(Math.floor((max+60)/(j+1)))),max+60),tags=Array.from({length:max+61},(_,d)=>[0,1,2,3,4,5,6,7,8].filter(j=>d%(j+1)===0));
 let bank=cfg.start||[empty],log=[];
 for(let d=(cfg.d0||0)+1;d<=max;d++){
  const L=Math.min(d-1,cfg.look||22),G=new Map,kids=[],tag=tags[d];
  function model(r){let key=r.map((s,j)=>s.slice(0,Math.floor(L/(j+1)))).join("|");if(G.has(key))return G.get(key);
   let a=r.map((_,j)=>localProduct(r,L,j)),cov=Array.from({length:L},()=>new Float64Array(L)),bound=new Int32Array(L);
   for(let t=1;t<=L;t++){if(pc[d+t]&1){cov[t-1][t-1]++;bound[t-1]++;}for(let j of tags[d+t])for(let m=t;m<=L;m++){let v=a[j][m-t];if(!v)continue;bound[m-1]+=Math.abs(v);for(let n=t;n<=m;n++)cov[m-1][n-1]+=v*a[j][n-t];}}
   for(let i=0;i<L;i++)for(let j=0;j<=i;j++){let x=cov[i][j]+(i===j?.04:0);for(let k=0;k<j;k++)x-=cov[i][k]*cov[j][k];cov[i][j]=i===j?Math.sqrt(Math.max(.00001,x)):x/cov[j][j];}
   function white(x){let y=Float64Array.from(x);for(let i=0;i<L;i++){for(let j=0;j<i;j++)y[i]-=cov[i][j]*y[j];y[i]/=cov[i][i];}return y;}
   const ops=[];for(let mask=0;mask<(1<<tag.length);mask++){let v=new Int32Array(L+1);for(let k=0;k<tag.length;k++){let s=mask>>k&1?1:-1;for(let i=0;i<=L;i++)v[i]+=s*a[tag[k]][i];}let w=white(v.slice(1)),norm=w.reduce((x,v)=>x+v*v,0);ops.push({mask,v,w,norm});}
   let t={ops,white,bound};G.set(key,t);return t;
  }
  for(const r of bank){let p=localProduct(r,d+L),m=model(r),v=p.slice(d+1),wh=m.white(v),ss=wh.reduce((x,y)=>x+y*y,0);
   for(const op of m.ops){let cur=p[d]+op.v[0];if(Math.abs(cur)>1)continue;
    if(d===1&&!(op.mask&1))continue;
    if(d===2&&cfg.in2&&((op.mask&1)?1:-1)!==cfg.in2)continue;
    if(d===3&&cfg.out3&&cur!==cfg.out3)continue;
    let invalid=false;for(let i=0;i<L;i++)if(Math.abs(v[i]+op.v[i+1])>m.bound[i]){invalid=true;break;}if(invalid)continue;
    let sc=ss+op.norm;for(let i=0;i<L;i++)sc+=2*wh[i]*op.w[i];
    let noise=cfg.noise??1.4;sc+=noise*Math.log(-Math.log(uniform()));kids.push([sc,r,op.mask]);
   }
  }
  if(!kids.length){log.push([d,0,0]);break;}
  kids.sort((a,b)=>a[0]-b[0]);let nex=[],seen=new Map;
  for(let k of kids){let r=instantiate(k[1],d,tag,k[2]);if(d>=18&&cfg.groupCap){let key=r.map((s,j)=>s.slice(0,Math.floor(12/(j+1)))).join("|"),n=seen.get(key)||0;if(n>=cfg.groupCap)continue;seen.set(key,n+1);}nex.push(r);if(nex.length>=B)break;}
  log.push([d,kids.length,nex.length]);bank=nex;
 }
 return {r:bank,log};
}
"use strict";

// A word contains the signs of its positive indices, with constant coefficient one.
function product(words, horizon, omit = -1) {
  let coefficients = Array(horizon + 1).fill(0);
  coefficients[0] = 1;
  for (let i = 0; i < words.length; ++i) {
    if (i === omit) continue;
    const next = coefficients.slice(), weight = i + 1;
    for (let j = 1; j <= words[i].length && j * weight <= horizon; ++j) {
      const sign = words[i][j - 1] === "+" ? 1 : -1;
      for (let d = j * weight; d <= horizon; ++d) {
        next[d] += sign * coefficients[d - j * weight];
        if (!Number.isSafeInteger(next[d])) throw Error("integer overflow");
      }
    }
    coefficients = next;
  }
  return coefficients;
}
function checkBigInt(words, horizon) {
  let a = [1n, ...Array(horizon).fill(0n)];
  for (let w = 1; w <= 9; ++w) {
    const b = a.slice();
    if (words[w - 1].length < Math.floor(horizon / w)) throw Error("incomplete row");
    for (let d = w; d <= horizon; d += w) {
      const sign = words[w - 1][d / w - 1];
      if (sign !== "+" && sign !== "-") throw Error("invalid sign");
      for (let k = d; k <= horizon; ++k) b[k] += (sign === "+" ? 1n : -1n) * a[k - d];
    }
    a = b;
  }
  return a.map(v => {
    if (v < -1n || v > 1n) throw Error("nonflat product");
    return Number(v);
  });
}

function sharedBeam(rows,D,H,options={}){
 if(3*(D+1)<=H)throw Error("quadratic prefix bound");let g=options.seed||1;const rand=()=>{g=(Math.imul(g,1664525)+1013904223)>>>0;return(g+.5)/4294967296;};
 const low=rows.map((r,j)=>r.slice(0,Math.floor(D/(j+1)))),base=product(low,H);if(base.slice(0,D+1).some(z=>Math.abs(z)>1))throw Error("invalid seed");
 const cof=low.map((_,j)=>Int32Array.from(product(low,H-D-1,j))),pair=low.map((s,j)=>low.map((_,i)=>j===i?null:Int32Array.from(product(low.map((r,k)=>k===i||k===j?"":r),Math.max(0,H-2*D-2)))));
 const parity=Uint8Array.from(product(Array.from({length:9},(_,i)=>"+".repeat(Math.floor(H/(i+1)))),H),v=>v&1),groups=Array.from({length:H+1},(_,d)=>Array.from({length:9},(_,i)=>i).filter(i=>d%(i+1)===0));
 const signs=groups.map(gr=>Array.from({length:1<<gr.length},(_,m)=>gr.map((_,j)=>m>>j&1?1:-1)));
 let bank=[{b:Int32Array.from(base),path:""}],B=options.beam||140,visited=0,last=D,win=null,heights=[];
 function toWords(path){const out=low.slice();for(let i=0;i<path.length;i++)for(let j=0;j<groups[D+i+1].length;j++)out[groups[D+i+1][j]]+=path.charCodeAt(i)>>j&1?"+":"-";return out;}
 for(let d=D+1;d<=H;d++){
 const ahead=Math.min(D,H-d,options.look||D),lens=ahead,gr=groups[d],sigs=signs[d];
 const mat=Array.from({length:lens},()=>new Float64Array(lens));
 for(let e=d+1;e<=d+lens;e++){for(const j of groups[e]){const v=cof[j];for(let a=e;a<=d+lens;a++)if(v[a-e])for(let b=e;b<=a;b++)mat[a-d-1][b-d-1]+=v[a-e]*v[b-e];}if(parity[e])mat[e-d-1][e-d-1]+=1;}
 for(let i=0;i<lens;i++){for(let j=0;j<=i;j++){let t=mat[i][j]+(i===j?.05:0);for(let k=0;k<j;k++)t-=mat[i][k]*mat[j][k];mat[i][j]=i===j?Math.sqrt(Math.max(t,1e-8)):t/mat[j][j];}}
 function white(x){let y=new Float64Array(lens);for(let i=0;i<lens;i++){let v=x[i];for(let j=0;j<i;j++)v-=mat[i][j]*y[j];y[i]=v/mat[i][i];}return y;}
 const ops=sigs.map((sg,mask)=>{const v=new Int32Array(H-d+1);for(let k=0;k<v.length;k++)for(let j=0;j<gr.length;j++)v[k]+=sg[j]*cof[gr[j]][k];const wv=white(v.slice(1,lens+1));let scale=0;for(let v of wv)scale+=v*v;return{mask,v,wv,scale,sg};});
 const kids=[];for(const state of bank){let b=state.b,wb=white(b.slice(d+1,d+lens+1));let ss=0;for(let x of wb)ss+=x*x;
 for(let op of ops){if(Math.abs(b[d]+op.v[0])>1)continue;let v=ss+op.scale;for(let i=0;i<lens;i++)v+=2*wb[i]*op.wv[i];let sc=v;if(options.noise)sc+=options.noise*Math.log(-Math.log(rand()));kids.push({state,op,sc});visited++;}}
 if(!kids.length)break;kids.sort((a,b)=>a.sc-b.sc);const keep=[],seen=new Set;for(let {state,op} of kids){const b=state.b.slice(),k0=op.v.length;for(let k=0;k<k0;k++)b[d+k]+=op.v[k];
 if(2*d<=H){for(let j=0;j<gr.length;j++)for(let i=0;i<j;i++){const q=pair[gr[j]][gr[i]],mul=op.sg[j]*op.sg[i];for(let n=2*d;n<=H;n++)b[n]+=mul*q[n-2*d];}}
 // A product of three unassigned terms exceeds H, so these pair terms are exact.
 for(let e=D+1;e<d&&d+e<=H;e++){const old=groups[e],bits=state.path.charCodeAt(e-D-1);for(let j=0;j<gr.length;j++)for(let i=0;i<old.length;i++)if(gr[j]!==old[i]){const q=pair[gr[j]][old[i]],mul=op.sg[j]*(bits>>i&1?1:-1);for(let n=d+e;n<=H;n++)b[n]+=mul*q[n-d-e];}}
 const path=state.path+String.fromCharCode(op.mask);if(d===H){const wr=toWords(path),coefficients=checkBigInt(wr,H);win={rows:wr,coefficients};last=H;return{win,last,visited,heights};}
 let key=Array.from(b.slice(d+1)).join(",");if(H-d>D)key+="|"+path.slice(0,H-d-D);if(seen.has(key))continue;seen.add(key);keep.push({b,path});if(keep.length>=B)break;}
 bank=keep;last=d;heights.push([d,kids.length,bank.length]);if(!bank.length)break;
 }return{win,last,visited,heights,last_rows:bank.length?toWords(bank[0].path):null};}


if(require.main===module){
  const ens=newEnsemble({seed:97502,width:800,look:28,groupCap:120,noise:1.7,in2:-1,out3:-1,stop:68});
  if(ens.r.length!==800)throw Error("discovery ensemble size changed");
  const out=sharedBeam(ens.r[32],68,112,{beam:1600,look:68,noise:.3,seed:107});
  const rows=out.last_rows,through=out.last,coefficients=checkBigInt(rows,through);
  console.log(JSON.stringify({through,rows,coefficients},null,2));
}
