"use strict";
const {product,signRows}=require('./frozen-raw-search');
const {exactBridge}=require('./fixed-first-mixed');
const {ghost,rowCandidates}=require('./singleton-candidates');
function shifted(base,exclusions,req){
 const {low=45,mid=60,pivot=83,knownF=91,knownC=97,N=139,part=0,parts=1,cap0=2000000,cap1=60000,cap2=20000,preCap=1000}=req;
 if(Math.min(knownC,knownF)<pivot||2*(pivot+1)<=N)throw Error('invalid cutoffs');
 const c=product(signRows(base,knownC),knownC),par=Array(N+1).fill(0);par[0]=1;for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)par[n]^=par[n-k];
 function target(H){return Array.from({length:H+1},(_,n)=>n<=knownC?c[n]:0);}
 function opt(H){return {first:base[0].slice(0,Math.min(knownF,H)),freeSites:Array.from({length:H+1},(_,n)=>n).filter(n=>n>knownC&&par[n]),prefer:base};}
 const known=Math.min(knownF,knownC),g=ghost(c.slice(0,known+1)),f=ghost([1,...Array.from(base[0].slice(0,known),v=>v==='+'?1:-1)]),q=g.map((x,i)=>(x-f[i]+1000003)%1000003);
 const cache=new Map();function allow(w){
  for(const k of [7,5,3,2]){const key=k+':'+w[k-1];if(!cache.has(key)){
   const r=rowCandidates(q,k,[2,3,4,5,6,7,8,9].filter(l=>l!==k),known,{initial:w[k-1],cap:preCap,stop:1});cache.set(key,r.hits>0||!r.complete);
  }if(!cache.get(key))return false;}return true;
 }
 let data={req,stage:null,seeds:0,pivots:0,retained:0,visits1:0,visits2:0,capped1:[],capped2:[],witnesses:[],examples:[]};
 const h=2*low+1,h2=2*mid+1,w0=target(h),o0=opt(h),w1=target(h2),o1=opt(h2),w2=target(N),o2={...opt(N),maxLeaves:1};
 const group=[];data.stage=exactBridge(base,low,w0,mid,cap0,(w,id)=>{if(id%parts===part)group.push([id,w]);},o0);
 for(const [id,w] of group){
  if(!allow(w))continue;data.seeds++;
  const r=exactBridge(w,mid,w1,pivot,cap1,(v,j)=>{
   ++data.pivots;const separate=exclusions.every(({rows,H})=>v.some((z,k)=>{const limit=Math.floor(H/(k+1));return k%2===0&&z.slice(0,limit)!==rows[k].slice(0,limit);}));if(!separate||!allow(v))return;
   ++data.retained;const y=exactBridge(v,pivot,w2,N,cap2,raw=>{data.witnesses.push([id,j,raw]);},o2);
   data.visits2+=y.visits;if(!y.complete){data.capped2.push([id,j,y.reason]);if(data.examples.length<(req.samples||0))data.examples.push({id,j,words:v});}
  },o1);data.visits1+=r.visits;if(!r.complete)data.capped1.push(id);
 }return data;
}
module.exports={shifted};