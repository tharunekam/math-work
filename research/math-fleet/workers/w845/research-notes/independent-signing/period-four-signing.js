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
 const ahead=Math.min(H-d,options.look||H),lens=ahead,gr=groups[d],sigs=signs[d];
 const mat=Array.from({length:lens},()=>new Float64Array(lens));
 for(let e=d+1;e<=d+lens;e++){for(const j of groups[e]){const v=cof[j];for(let a=e;a<=d+lens;a++)if(v[a-e])for(let b=e;b<=a;b++)mat[a-d-1][b-d-1]+=v[a-e]*v[b-e];}if(parity[e])mat[e-d-1][e-d-1]+=1;}
 // Reference covariance of the remaining quadratic terms.
 for(let e=d+1;e<=d+lens;e++)for(let f=D+1;f<=e && e+f<=d+lens;f++){
  for(let j of groups[e])for(let i of groups[f]){if(i===j||(e===f&&i>=j))continue;
   const ar=pair[i][j],off=e+f-d-1;for(let k=off;k<lens;k++){const v=ar[k-off];if(!v)continue;for(let t=off;t<=k;t++)mat[k][t]+=v*ar[t-off];}
  }}
 for(let i=0;i<lens;i++){for(let j=0;j<=i;j++){let t=mat[i][j]+(i===j?.05:0);for(let k=0;k<j;k++)t-=mat[i][k]*mat[j][k];mat[i][j]=i===j?Math.sqrt(Math.max(t,1e-8)):t/mat[j][j];}}
 function white(x){let y=new Float64Array(lens);for(let i=0;i<lens;i++){let v=x[i];for(let j=0;j<i;j++)v-=mat[i][j]*y[j];y[i]=v/mat[i][i];}return y;}
 const ops=sigs.map((sg,mask)=>{const v=new Int32Array(H-d+1);for(let k=0;k<v.length;k++)for(let j=0;j<gr.length;j++)v[k]+=sg[j]*cof[gr[j]][k];const wv=white(v.slice(1,lens+1));let scale=0;for(let v of wv)scale+=v*v;return{mask,v,wv,scale,sg};});
 const oldCols=[];
 for(let h=D+1;h<d&&h<=lens;h++)for(let k=0;k<gr.length;k++)for(let j=0;j<groups[h].length;j++){const v=groups[h][j];if(v===gr[k])continue;
  let raw=new Float64Array(lens),ar=pair[gr[k]][v];for(let n=h-1;n<lens;n++)raw[n]=ar[n-h+1]||0;
  oldCols.push({h,k,j,a:white(raw)});
 }
 const same=[];for(let k=0;k<gr.length;k++)for(let j=0;j<k;j++){if(d>lens)continue;let raw=new Float64Array(lens),ar=pair[gr[k]][gr[j]];for(let n=d-1;n<lens;n++)raw[n]=ar[n-d+1]||0;same.push({k,j,a:white(raw)});}
 for(let o of ops){o.total=o.wv.slice();for(let c of same){let v=o.sg[c.j]*o.sg[c.k];for(let n=0;n<lens;n++)o.total[n]+=v*c.a[n];}}
 const kids=[];for(const state of bank){const b=state.b,wb=white(b.slice(d+1,d+lens+1)),adj=gr.map(()=>new Float64Array(lens));
 for(let c of oldCols){let v=state.path.charCodeAt(c.h-D-1)>>c.j&1?1:-1;let z=adj[c.k];for(let n=0;n<lens;n++)z[n]+=v*c.a[n];}
 for(let op of ops){if(Math.abs(b[d]+op.v[0])>1)continue;let sc=0;
 for(let n=0;n<lens;n++){let y=wb[n]+op.total[n];if(oldCols.length)for(let k=0;k<gr.length;k++)y+=op.sg[k]*adj[k][n];sc+=y*y;}
 if(options.noise)sc+=options.noise*Math.log(-Math.log(rand()));kids.push({state,op,sc});visited++;}}
 if(!kids.length)break;kids.sort((a,b)=>a.sc-b.sc);const keep=[],seen=new Set;for(let {state,op} of kids){const b=state.b.slice(),k0=op.v.length;for(let k=0;k<k0;k++)b[d+k]+=op.v[k];
 if(2*d<=H){for(let j=0;j<gr.length;j++)for(let i=0;i<j;i++){const q=pair[gr[j]][gr[i]],mul=op.sg[j]*op.sg[i];for(let n=2*d;n<=H;n++)b[n]+=mul*q[n-2*d];}}
 // A product of three unassigned terms exceeds H, so these pair terms are exact.
 for(let e=D+1;e<d&&d+e<=H;e++){const old=groups[e],bits=state.path.charCodeAt(e-D-1);for(let j=0;j<gr.length;j++)for(let i=0;i<old.length;i++)if(gr[j]!==old[i]){const q=pair[gr[j]][old[i]],mul=op.sg[j]*(bits>>i&1?1:-1);for(let n=d+e;n<=H;n++)b[n]+=mul*q[n-d-e];}}
 const path=state.path+String.fromCharCode(op.mask);if(d===H){const wr=toWords(path),coefficients=checkBigInt(wr,H);win={rows:wr,coefficients};last=H;return{win,last,visited,heights};}
 let key=Array.from(b.slice(d+1)).join(",");if(H-d>D)key+="|"+path.slice(0,H-d-D);if(seen.has(key))continue;seen.add(key);keep.push({b,path});if(keep.length>=B)break;}
 bank=keep;last=d;heights.push([d,kids.length,bank.length]);if(!bank.length)break;
 }return{win,last,visited,heights,last_rows:bank.length?toWords(bank[0].path):null};}


if(require.main===module) {
  const fs=require('node:fs');
  const seed=JSON.parse(fs.readFileSync(process.argv[2],'utf8')).rows;
  const target=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
  const c=checkBigInt(target.rows,target.degree);
  if(JSON.stringify(c)!==JSON.stringify(target.coefficients)) throw Error('coefficient mismatch');
  if(process.argv[4]==='search'){
    const one=sharedBeam(seed,46,119,{beam:900,look:119,noise:.4,seed:659});
    if(!one.win) throw Error('first search missed');
    let rows=one.win.rows,degree=119; const heights=[degree],visited=[one.visited];
    for (const D of [54,60]){
      const next=sharedBeam(rows,D,122,{beam:1400,look:122,seed:385+D,noise:.4});
      const words=next.win?.rows||next.last_rows;
      if(!words||next.last<=degree) throw Error('extension missed');
      rows=words; degree=next.last; heights.push(degree); visited.push(next.visited);
    }
    if(JSON.stringify(rows)!==JSON.stringify(target.rows)) throw Error('search mismatch');
    console.log(JSON.stringify({heights,visited,verified:c.length}));
  } else console.log(JSON.stringify({degree:target.degree,verified:c.length}));
}
