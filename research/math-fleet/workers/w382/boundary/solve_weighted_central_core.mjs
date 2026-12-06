/** Reconstruct the weighted branch certificate. The exact checker uses only integers. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {exactCap23} from './raw_split.mjs';
function physicalRelaxation(core,small,ranks){
 const right=BigInt(core),full=(1n<<45n)-1n;
 const bits=Array.from({length:90},(_,i)=>1n<<BigInt(i));
 const pop=w=>w.toString(2).replaceAll('0','').length;
 const rows=new Map();
 function add(mask,cap,reason){if(!mask){if(cap<0)throw Error('inconsistent core');return;}const key=Number(mask);if(cap<0)throw Error('inconsistent constraint');if(cap>=pop(mask))return;const old=rows.get(key);if(!old||cap<old.cap)rows.set(key,{mask:key,cap,reason});}
 let banned=0n;
 for(let a=0;a<45;a++)for(let d=1;a+3*d<90;d++){
   const both=bits[a]|bits[a+d]|bits[a+2*d]|bits[a+3*d],tail=both>>45n;
   if((tail&right)!==tail)continue;
   const left=both&full,cap=pop(left)-1;
   add(left,cap,['ap',a,d]);
   if(cap===0)banned|=left;
 }
 const available=full^banned, allowed=available|(right<<45n);
 const widths=[...Array(17)].map((_,i)=>i+4).concat([21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]);
 for(let step=1;step<=29;step++)for(let a=0;a<45;a++){
   let left=0n,pattern=0,rightCount=0;
   for(let n=1;n<=45&&a+(n-1)*step<90;n++){
     const p=a+(n-1)*step,flag=bits[p];
     if(allowed&flag){if(n<=20)pattern+=2**(n-1);if(p<45)left|=flag;else rightCount++;}
     if(n>=4){const upper=(n<=20?small[pattern]:ranks[n])-rightCount;add(left,upper,['interval',a,step,n]);}
   }
 }
 const geometry=[...rows.values()],edges=new Map();
 const active=[];for(let i=0;i<45;i++)if(available&bits[i])active.push(i);
 for(const r of geometry){
   const mask=BigInt(r.mask)&available;
   if(mask&&r.cap<pop(mask)){const k=Number(mask),old=edges.get(k);if(!old||r.cap<old.cap)edges.set(k,{...r,mask:k});}
 }
 const edgeSet=[...edges.values()];
 for(const i of active)edgeSet.push({mask:2**i,cap:1,reason:['point',i]});
 return {active,banned:Number(banned),rows:edgeSet};
}
function fractionalBound(model){
 const {active,rows}=model,m=rows.length,n=active.length,eps=1e-9;
 const basic=Int32Array.from({length:m},(_,i)=>n+i),cols=Int32Array.from({length:n},(_,i)=>i);
 const table=Array.from({length:m+1},()=>new Float64Array(n+1));
 for(let i=0;i<m;i++){const mask=BigInt(rows[i].mask);for(let j=0;j<n;j++)table[i][j]=Number((mask>>BigInt(active[j]))&1n);table[i][n]=rows[i].cap;}
 for(let j=0;j<n;j++)table[m][j]=-1;
 let rounds=0;
 for(;;){
   let s=-1;
   for(let j=0;j<n;j++)if(table[m][j]<-eps&&(s<0||table[m][j]<table[m][s]-eps||(Math.abs(table[m][s]-table[m][j])<=eps&&cols[j]<cols[s])))s=j;
   if(s<0)break;
   let r=-1;for(let i=0;i<m;i++)if(table[i][s]>eps){
     const q=table[i][n]/table[i][s],old=r<0?Infinity:table[r][n]/table[r][s];
     if(r<0||q<old-eps||(Math.abs(q-old)<=eps&&basic[i]<basic[r]))r=i;
   }
   if(r<0||++rounds>225)return {actual:null,rounds,denom:null,solution:null};
   const pivot=table[r][s];
   for(let i=0;i<=m;i++)if(i!==r&&Math.abs(table[i][s])>1e-13){
     const scale=table[i][s]/pivot;
     for(let j=0;j<=n;j++)if(j!==s)table[i][j]-=table[r][j]*scale;
     table[i][s]=-scale;
   }
   for(let j=0;j<=n;j++)if(j!==s)table[r][j]/=pivot;
   table[r][s]=1/pivot;
   const t=cols[s];cols[s]=basic[r];basic[r]=t;
 }
 const prices=[];for(let j=0;j<n;j++)if(cols[j]>=n&&table[m][j]>eps)prices.push([cols[j]-n,table[m][j]]);
 const actual=table[m][n],solution=Array(45).fill(0);
 for(let i=0;i<m;i++)if(basic[i]<n)solution[active[basic[i]]]=table[i][n];
 for(const denom of [1,2,3,4,6,8,12,24,60,120,1000,10000,1000000]){
   const wc=prices.map(([i,float])=>[i,Math.ceil(float*denom-1e-7)]);
   const cover=new Int32Array(45);let cost=0;
   for(const [i,k]of wc){cost+=rows[i].cap*k;for(const p of active)if(Math.floor(rows[i].mask/2**p)%2)cover[p]+=k;}
   if(active.every(p=>cover[p]>=denom)&&cost<(model.goal??20)*denom)return {actual,rounds,denom,cost,weighted:wc.map(([i,k])=>[k,rows[i]])};
 }
 return {actual,rounds,denom:null,solution};
}
function pruneRows(rows){
 const count=v=>{v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 const codes=rows.map(r=>[r.mask|0,Math.floor(r.mask/2**32),r.cap]);
 return rows.filter((r,i)=>{
   if(r.reason[0]==='point')return true;
   const [l,h,b]=codes[i];
   for(let k=0;k<codes.length;k++){
     if(k===i||codes[k][2]>b)continue;
     if(codes[k][2]+count(l&~codes[k][0])+count(h&~codes[k][1])<=b)return false;
   }
   return true;
 });
}
function boundTree(model,limit,small){
 const mask=(1n<<45n)-1n,base=model.rows.map((r,i)=>({...r,mask:BigInt(r.mask),index:i}));
 const pc=w=>w.toString(2).replaceAll('0','').length;
 const bits=Array.from({length:45},(_,i)=>1n<<BigInt(i));
 const stats={nodes:0,lp:0,terminal:0,unit:0,lp_rows:0,max_depth:0};
 function solve(on,off,depth){
   if(++stats.nodes>limit)throw Error('node budget '+limit);
   stats.max_depth=Math.max(stats.max_depth,depth);
   const implied=[];
   for(;;){
     let changed=false;
     for(const r of base){
       const selected=pc(r.mask&on);
       if(selected>r.cap){stats.terminal++;return {implied,conflict:r.index};}
       if(selected===r.cap){const forced=r.mask&~(on|off);if(forced){off|=forced;implied.push(r.index);changed=true;}}
     }
     if(!changed)break;
   }
   stats.unit+=implied.length;
   const goal=20-pc(on),active=model.active.filter(p=>!((on|off)&bits[p]));
   if(goal<=0)throw Error('surviving twenty-point left selection');
   if(active.length<goal){stats.terminal++;return {implied,by_size:true};}
   const avail=mask&~(on|off),cap=[0],via=[];
   for(let stop=1;stop<=45;stop++){
     let best=Infinity,step=null;
     for(let width=1;width<=Math.min(20,stop);width++){
       const start=stop-width,m=(1n<<BigInt(width))-1n;
       const unknown=Number((avail>>BigInt(start))&m),fixed=Number((on>>BigInt(start))&m);
       const bound1=small[unknown],bound2=small[unknown|fixed]-pc(BigInt(fixed));
       const b=cap[start]+Math.min(bound1,bound2);
       if(b<best){best=b;step=[start,Math.min(bound1,bound2),bound2<bound1];}
     }
     cap.push(best);via.push(step);
   }
   if(cap[45]<goal){
     const tiles=[];for(let n=45;n;){const v=via[n-1];tiles.push([v[0],n,v[1],v[2]]);n=v[0];}
     stats.terminal++;return {implied,tiles};
   }
   const rows=[],dedup=new Map();
   for(const r of base){
     const left=r.mask&~(on|off),cap=r.cap-pc(r.mask&on);
     if(!left)continue;
     const word=Number(left);
     if(r.reason[0]!=='point'&&cap>=pc(left))continue;
     const old=dedup.get(word);
     if(old===undefined){dedup.set(word,rows.length);rows.push({mask:word,cap,reason:r.reason,index:r.index});}
     else if(rows[old].cap>cap)rows[old]={mask:word,cap,reason:r.reason,index:r.index};
   }
   const opt=fractionalBound({active,rows,goal});
   stats.lp++;stats.lp_rows+=rows.length;
   if(opt.denom){stats.terminal++;return {implied,denom:opt.denom,cost:opt.cost,
        weights:opt.weighted.map(([k,r])=>[r.index,k])};}
   let branch=-1,best=-1;
   for(const j of active){const f=opt.solution?.[j]??0,score=Math.min(f,1-f);if(score>best+1e-10){best=score;branch=j;}}
   if(branch<0)throw Error('no active site');
   if(best<1e-7){const weight=Array(45).fill(0);for(const row of rows){const score=1/(1+row.cap)**2;for(const j of active)if(Math.floor(row.mask/2**j)%2)weight[j]+=score;}branch=active.reduce((a,b)=>weight[b]>weight[a]?b:a);}
   const excluded=solve(on,off|bits[branch],depth+1);
   const included=solve(on|bits[branch],off,depth+1);
   return {implied,branch,excluded,included};
 }
 const proof=solve(0n,BigInt(model.banned),0);
 return {stats,proof};
}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const expected=read('matrix/central-compatibility/core-1767.json'),cap=exactCap23().subarray(0,2**20);
const model=physicalRelaxation(expected.core,cap,read('../census/maxima-through-45.json').caps);
model.rows=pruneRows(model.rows);
assert.deepEqual(model.rows,expected.rows);
const result=boundTree(model,10000,cap);
assert.deepEqual(result.stats,expected.stats);
console.log(JSON.stringify(result));
