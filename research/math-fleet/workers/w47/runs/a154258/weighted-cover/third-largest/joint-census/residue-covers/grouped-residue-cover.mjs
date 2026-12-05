#!/usr/bin/env node
import {readFileSync} from "node:fs";

function groupedCover(n,columns,w,opts={}){
 let nodes=0,cuts=0;const started=Date.now(),rounds=opts.rounds??12;
 function visit(rows,ids,wild){
  if(++nodes>(opts.maxNodes??1e7)||Date.now()-started>(opts.ms??1e9))throw Error("limit "+nodes);
  const N=rows.length;if(N<=wild)return true;
  const A=[];
  for(let id of ids){const c=columns[id],v=new Uint16Array(N),cnt=new Uint16Array(c.width);let mx=0;
    for(let i=0;i<N;i++){v[i]=c.entries[rows[i]];mx=Math.max(mx,++cnt[v[i]]);}
    if(mx<=(opts.cap??5)){wild+=mx;if(wild>=N)return true;}
    else A.push({id,width:c.width,v,cnt,h:new Uint32Array(c.width),ok:Uint8Array.from(cnt,v=>v>0?1:0),bound:new Uint32Array(c.width),peak:0});}
  if(!A.length){cuts++;return false;}
  const G=[];let at=0;
  while(at<A.length){let grp=[A[at++]];let size=grp[0].width;
    while(grp.length<3&&at<A.length&&size*A[at].width<=(opts.product??6000)){grp.push(A[at++]);size*=grp[grp.length-1].width;}
    const a=grp[0],b=grp[1],c=grp[2];let ab=b?new Uint32Array(a.width*b.width):null;
    let ac=c?new Uint32Array(a.width*c.width):null,bc=c?new Uint32Array(b.width*c.width):null,abc=c?new Uint32Array(size):null;
    G.push({grp,ab,ac,bc,abc,best:0,labels:[]});}
  const weight=new Uint16Array(N).fill(256),load=new Uint16Array(N),wh=new Uint16Array(4097);
  for(let it=0;it<rounds;it++){let total=0,cap=0;wh.fill(0);load.fill(0);for(let w of weight){wh[w]++;total+=w;}
    if(wild){let h=4096,left=wild;while(wh[h]<left)left-=wh[h--];for(let i=0;i<N;i++)if(weight[i]>h||(weight[i]===h&&left-->0)){load[i]++;cap+=weight[i];}}
    for(const a of A){a.h.fill(0);a.bound.fill(0);a.peak=0;for(let i=0;i<N;i++)a.h[a.v[i]]+=weight[i];for(let k=0;k<a.width;k++)if(a.ok[k]&&a.h[k]>a.peak)a.peak=a.h[k];}
    for(const G0 of G){const [a,b,c]=G0.grp;let best=-1,aa=-1,bb=-1,cc=-1;
      if(!b){for(let j=0;j<a.width;j++)if(a.ok[j]){a.bound[j]=a.h[j];if(a.h[j]>best){best=a.h[j];aa=j;}}}
      else {const {ab,ac,bc,abc}=G0;ab.fill(0);if(c){ac.fill(0);bc.fill(0);abc.fill(0);}
        for(let i=0;i<N;i++){const j=a.v[i],k=b.v[i],idx=j*b.width+k,w=weight[i];ab[idx]+=w;if(c){let l=c.v[i];ac[j*c.width+l]+=w;bc[k*c.width+l]+=w;abc[idx*c.width+l]+=w;}}
        for(let j=0;j<a.width;j++)if(a.ok[j])for(let k=0;k<b.width;k++)if(b.ok[k]){const idx=j*b.width+k,tw=a.h[j]+b.h[k]-ab[idx];
          if(!c){if(tw>a.bound[j])a.bound[j]=tw;if(tw>b.bound[k])b.bound[k]=tw;if(tw>best){best=tw;aa=j;bb=k;}}
          else for(let l=0;l<c.width;l++)if(c.ok[l]){const u=tw+c.h[l]-ac[j*c.width+l]-bc[k*c.width+l]+abc[idx*c.width+l];
            if(u>a.bound[j])a.bound[j]=u;if(u>b.bound[k])b.bound[k]=u;if(u>c.bound[l])c.bound[l]=u;
            if(u>best){best=u;aa=j;bb=k;cc=l;}}}}
      if(best<0){cuts++;return false;}G0.best=best;cap+=best;
      for(let i=0;i<N;i++)if(a.v[i]===aa||(b&&b.v[i]===bb)||(c&&c.v[i]===cc))load[i]++;}
    if(cap<total){cuts++;return false;}
    for(const g of G){const rest=cap-g.best;for(let a of g.grp)for(let k=0;k<a.width;k++)if(a.bound[k]+rest<total)a.ok[k]=0;}
    if(it+1===rounds||(it===0&&cap>2*total))break;
    for(let i=0;i<N;i++){let t=load[i],w=weight[i];if(!t)weight[i]=Math.min(4096,w+Math.max(1,w>>2));else if(t>1)weight[i]=Math.max(4,Math.floor(4*w/(3+t)));}}
  let pivot,options,score=-1;
  for(let c of A){const vals=[];let singleton=false;for(let k=0;k<c.width;k++)if(c.ok[k]){if(c.cnt[k]>1)vals.push(k);else if(c.cnt[k]===1)singleton=true;}if(singleton)vals.push(-1);if(!vals.length){cuts++;return false;}
    let impact=c.peak/Math.log2(1+vals.length);if(impact>score){pivot=c;options=vals;score=impact;}}
  const next=A.filter(c=>c!==pivot).map(c=>c.id);
  for(let value of options){if(value<0){if(visit(rows,next,wild+1))return true;}else{let keep=new Uint16Array(N-pivot.cnt[value]),j=0;for(let i=0;i<N;i++)if(pivot.v[i]!==value)keep[j++]=rows[i];if(visit(keep,next,wild))return true;}}
  return false;
 }
 const feasible=visit(Uint16Array.from({length:n},(_,i)=>i),Array.from({length:columns.length},(_,i)=>i),w);return {feasible,nodes,cuts};
}

const tokens=readFileSync(0,"utf8").trim().split(/\s+/);
let at=0;
function next() {
  const t=tokens[at++];
  if (!t || !/^[0-9]+$/.test(t)) throw Error("expected a nonnegative integer");
  const n=Number(t);
  if (!Number.isSafeInteger(n)) throw Error("integer overflow");
  return n;
}
const rowCount=next(),columnCount=next(),wildcards=next();
if (rowCount===0 || rowCount>65535 || columnCount>65534) throw Error("unsupported matrix size");
const columns=[];
for (let j=0;j<columnCount;j++) {
  const width=next();
  if (!width || width>65535) throw Error("unsupported column width");
  const entries=new Uint16Array(rowCount);
  for (let i=0;i<rowCount;i++) {
    const v=next();
    if (v>=width) throw Error("label out of range");
    entries[i]=v;
  }
  columns.push({width,entries});
}
if(at!==tokens.length)throw Error("trailing input");

const args=process.argv.slice(2);
if(args.length!==6||args[0]!=="--rounds"||args[2]!=="--sparse-cap"||args[4]!=="--group-limit")throw Error("expected --rounds n --sparse-cap h --group-limit P");
const rounds=Number(args[1]),cap=Number(args[3]),product=Number(args[5]);
if(!Number.isInteger(rounds)||rounds<1||rounds>256||!Number.isInteger(cap)||cap<1||cap>65535||!Number.isInteger(product)||product<1||product>1000000)throw Error("bad parameters");
console.log(JSON.stringify(groupedCover(rowCount,columns,wildcards,{rounds,cap,product})));
