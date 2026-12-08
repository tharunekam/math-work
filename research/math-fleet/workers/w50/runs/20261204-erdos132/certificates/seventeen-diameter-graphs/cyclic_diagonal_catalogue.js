"use strict";
function ptolemyRow(rank){
 const result=[];const diag=[rank[1],rank[4]],left=[rank[0],rank[5]],right=[rank[2],rank[3]];
 const coefficient=(pair,a,b)=>+(a<pair[0]&&b<pair[1])+(a!==b&&b<pair[0]&&a<pair[1]);
 for(let a=0;a<8;a++)for(let b=a;b<8;b++)result.push(coefficient(diag,a,b)-coefficient(left,a,b)-coefficient(right,a,b));
 return result;
}
function ptolemyTables(bits){
 let ordinary="",cyclic="",generalCount=0,circleCount=0;
 for(let i=0;i<bits.length;i++){let normal=0,rim=0;const init=parseInt(bits[i],16);
   for(let j=0;j<4;j++)if(init&(1<<j)){
     const n=4*i+j,rs=Array.from({length:6},(_,k)=>1+((n>>(3*k))&7)),row=ptolemyRow(rs);
     const low=Math.min(...row),high=Math.max(...row);if(low<0||high===0){normal|=1<<j;generalCount++;}
     if(low<0&&high>0||low===0&&high===0){rim|=1<<j;circleCount++;}
   }
   ordinary+=normal.toString(16);cyclic+=rim.toString(16);
 }
 return {ordinary,cyclic,generalCount,circleCount};
}
function circleRankCatalogue(bits){
 const T=[];for(let i=0;i<8;i++)for(let j=i;j<8;j++)for(let k=j;k<8;k++){
   const V=[];for(const a of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])if(!V.some(b=>a.every((v,n)=>v===b[n])))V.push(a);
   T.push(V);
 }
 const old=ptolemyTables(bits).cyclic;let output="",signCount=0,count=0;
 for(let ix=0;ix<old.length;ix++){
   let valid=0;for(let p=0;p<4;p++)if(parseInt(old[ix],16)&(1<<p)){
     const code=4*ix+p,R=Array.from({length:6},(_,i)=>1+((code>>(3*i))&7));
     const [a,e,d,b,f,c]=R;if(Math.sign(e-f)!==Math.sign(a-c)*Math.sign(d-b))continue;signCount++;
     let pos=false,neg=false;
     // e(ab+cd)-f(ad+bc) in positive ordinary length gaps.
     for(const V of T){
       let value=0;for(const [i,j,k] of V){
         if(k<e)value+=+(i<a&&j<b)+(i<c&&j<d);
         if(k<f)value-=+(i<a&&j<d)+(i<b&&j<c);
       }
       if(value>0)pos=true;else if(value<0)neg=true;if(pos&&neg)break;
     }
     if(pos!==neg)continue;valid|=1<<p;count++;
   }
   output+=valid.toString(16);
 }
 return {bits:output,signCount,count};
}
function cyclicComparisons(base){
 const layouts=new Map(),tables=new Map();
 const signs=(a,b)=>{let x=0;if((a&-a)<(1<<(31-Math.clz32(b))))x|=1;if(a&b)x|=2;if((1<<(31-Math.clz32(a)))>(b&-b))x|=4;return x;};
 const support=(A,B,mask)=>{
   let key=((A<<8)|B)*8+mask,x=tables.get(key);if(x!==undefined)return x;
   let u=0,v=0;for(let z=A;z;z&=z-1){const bit=z&-z,q=(mask&1?B&~(2*bit-1):0)|(mask&2?B&bit:0)|(mask&4?B&(bit-1):0);if(q){u|=bit;v|=q;}}
   x=256*u+v;tables.set(key,x);return x;
 };
 const sg=[-1,0,1],triples=[];
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if(sg[a]===sg[b]*sg[c])triples.push([1<<a,1<<b,1<<c]);
 return function grade(arg){
  const m=arg.m;let edges=layouts.get(m);if(!edges){
    const ids=Array.from({length:m},()=>Array(m));let k=0;for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)ids[a][b]=k++;
    edges=[];for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++)edges.push([(1<<a)|(1<<b)|(1<<c)|(1<<d),ids[a][c],ids[b][d],ids[a][b],ids[c][d],ids[a][d],ids[b][c]]);
    layouts.set(m,edges);
  }
  let seed=arg.seed;
  for(;;){
   const current=base({...arg,seed});if(!current.ok||!current.circles?.length)return current;
   const ds=current.domains.slice();let changed=false;
   for(const [pins,...q] of edges){
     if(!current.circles.some(C=>(C&pins)===pins))continue;
     const sig=[signs(ds[q[0]],ds[q[1]]),signs(ds[q[2]],ds[q[3]]),signs(ds[q[4]],ds[q[5]])],allowed=[0,0,0];
     for(const t of triples)if((t[0]&sig[0])&&(t[1]&sig[1])&&(t[2]&sig[2]))for(let j=0;j<3;j++)allowed[j]|=t[j];
     if(!allowed[0])return {ok:false,rule:"cyclic-chord-comparison"};
     for(let j=0;j<3;j++){
       const a=q[2*j],b=q[2*j+1],value=support(ds[a],ds[b],allowed[j]),u=value>>8,v=value&255;
       if(u!==ds[a]||v!==ds[b])changed=true;ds[a]=u;ds[b]=v;
     }
   }
   if(!changed)return current;seed=ds;
  }
 };
}
function circleRankDomains(base,bits){
 const seen=new Map(),layouts=new Map(),table=new Uint8Array(262144),cnt=Array.from({length:256},(_,n)=>{let c=0;for(;n;n&=n-1)c++;return c;});
 for(let i=0;i<bits.length;i++){let n=parseInt(bits[i],16);for(let j=0;j<4;j++)table[4*i+j]=(n>>j)&1;}
 return function grade(arg){
   const m=arg.m;let layout=layouts.get(m);if(!layout){layout=[];const id=Array.from({length:m},()=>Array(m));let k=0;for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)id[a][b]=k++;
     for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)for(let d=c+1;d<m;d++)layout.push([(1<<a)|(1<<b)|(1<<c)|(1<<d),[id[a][b],id[a][c],id[a][d],id[b][c],id[b][d],id[c][d]]]);layouts.set(m,layout);}
   let seed=arg.seed;
   for(;;){const ret=base({...arg,seed});if(!ret.ok||!ret.circles?.length)return ret;
     const ds=ret.domains.slice();let change=false;
     for(const [mask,edges] of layout){if(!ret.circles.some(c=>(c&mask)===mask))continue;
       const masks=edges.map(e=>ds[e]);let key=0,cases=1;for(const x of masks){key=key*256+x;cases*=cnt[x];}if(cases>768)continue;
       let keep=seen.get(key);if(!keep){keep=[0,0,0,0,0,0];const pick=[];
         function visit(i,code){if(i===6){if(table[code])for(let j=0;j<6;j++)keep[j]|=pick[j];return;}
           for(let v=masks[i];v;v&=v-1){const x=v&-v;pick[i]=x;visit(i+1,code|((31-Math.clz32(x))<<(3*i)));}}
         visit(0,0);if(seen.size<250000)seen.set(key,keep);
       }
       if(!keep[0])return {ok:false,rule:"cyclic-diagonal-ratio"};
       for(let j=0;j<6;j++)if(ds[edges[j]]!==keep[j]){ds[edges[j]]=keep[j];change=true;}
     }
     if(!change)return ret;seed=ds;
   }
 };
}
module.exports={circleRankCatalogue,cyclicComparisons,circleRankDomains};
if(require.main===module){
  const fs=require("node:fs");
  const bits=fs.readFileSync(process.argv[2]||"thirteen-absolute-quartets.hex","utf8").trim();
  const answer=circleRankCatalogue(bits);
  console.log(JSON.stringify({afterComparison:answer.signCount,afterCubic:answer.count}));
  if(process.argv[3]&&answer.bits!==fs.readFileSync(process.argv[3],"utf8").trim())throw Error("circle catalogue mismatch");
}
