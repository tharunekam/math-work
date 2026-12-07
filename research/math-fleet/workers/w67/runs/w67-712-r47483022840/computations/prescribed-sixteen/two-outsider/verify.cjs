"use strict";
function model(word){
 const n=14,F=Array.from({length:n*n},()=>0),p=new Array(n).fill(0);
 let at=0,q=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  if(word[at++]==='1'){q++;p[a]++;p[b]++;p[c]++;for(const [i,j,k] of [[a,b,c],[a,c,b],[b,c,a]]){F[14*i+j]|=1<<k;F[14*j+i]|=1<<k;}}}
 if(at!==word.length)throw Error('bad word');return {F,p,q};
}
const pop=Array.from({length:16},(_,i)=>i.toString(2).replace(/0/g,'').length);
function flags(M,visit,target=334){
 const {F,p,q}=M,slack=q+3790-12*target;
 for(let u=0;u<14;u++)for(let v=0;v<u;v++){
 const W=Array.from({length:14},(_,i)=>i).filter(i=>i!==u&&i!==v);
 for(let C=0;C<=2;C++)for(let tu=0;tu<=slack;tu++)for(let tv=0;tu+tv<=slack;tv++){
 const bu=target-269-p[u]-C+tu,bv=target-269-p[v]-C+tv,h=q+bu+bv+C-(target-78),s=slack-tu-tv;
 if(h<0||bu<0||bv<0||bu>24||bv>24)continue;
 const cv=(1<<C)-1, domains=W.map(i=>Array.from({length:16},(_,a)=>a).filter(a=>{
 const b=p[i]+pop[a]-(target-284);if(b<0||b>h+s)return false;
 return !(F[14*u+v]>>i&1)||!(cv&a&(a>>2));}));
 if(domains.some(x=>!x.length))continue;
 const flag=W.map(i=>W.map(j=>(F[14*i+j]>>u&1)+2*(F[14*i+j]>>v&1)));
 const allowed=(i,a,j,b)=>{const m=a&b,t=flag[i][j];return 3 & ~((t&1?m&3:0)|(t&2?m>>2:0))};
 const budget=(i,a)=>p[W[i]]+pop[a]-(target-284);
 if(visit({W,u,v,p,h,s,C,bu,bv,domains,allowed,budget,F,flag,q,tu,tv})===false)return;
 }}
}
function propagate(ctx,dom){
 const {h,s,bu,bv,allowed,budget}=ctx;
 let again=true;while(again){again=false;
 const ranges=dom.map(d=>{let z=[4,0,4,0,5,0];for(const a of d){let x=pop[a&3],y=pop[a>>2],w=x+y;z=[Math.min(z[0],x),Math.max(z[1],x),Math.min(z[2],y),Math.max(z[3],y),Math.min(z[4],w),Math.max(z[5],w)]}return z});
 const totals=ranges.reduce((t,r)=>r.map((x,k)=>x+t[k]),[0,0,0,0,0,0]);if(totals[0]>bu||totals[1]<bu||totals[2]>bv||totals[3]<bv||totals[4]>bu+bv||totals[5]<bu+bv)return false;
 const minByVertex=[];for(let i=0;i<12;i++){
 const domain=dom[i],range=ranges[i];let lo=100;const left=[];
 for(const a of domain){
 const x=pop[a&3],y=pop[a>>2];if(totals[0]-range[0]+x>bu||totals[1]-range[1]+x<bu||totals[2]-range[2]+y>bv||totals[3]-range[3]+y<bv||totals[4]-range[4]+x+y>bu+bv||totals[5]-range[5]+x+y<bu+bv)continue;
 let f=0;for(let j=0;j<12;j++)if(i!==j&&dom[j].every(b=>allowed(i,a,j,b)===0))f++;
 if(f>Math.min(h,budget(i,a)))continue;
 left.push(a);lo=Math.min(lo,Math.max(f,budget(i,a)-s));
 }if(!left.length)return false;if(left.length<domain.length){dom[i]=left;again=true}minByVertex[i]=lo;
 }if(minByVertex.reduce((a,b)=>a+b,0)>2*h)return false;
 }return true;
}
function finishColour(ctx,masks,opts){
 const {W,F,h,budget,s,allowed}=ctx,keys=[],inc=Array.from({length:12},()=>[]),idx=Array.from({length:12},()=>[]),tri=[];
 for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){let k=keys.length;idx[i][j]=k;inc[i].push(k);inc[j].push(k);keys.push(allowed(i,masks[i],j,masks[j])|4);}
 for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)if(F[14*W[i]+W[j]]>>W[k]&1)tri.push([idx[i][j],idx[i][k],idx[j][k]]);
 const bounds=inc.map((_,i)=>[Math.max(0,budget(i,masks[i])-s),budget(i,masks[i])]);const ids=keys.map((_,i)=>i);
 function paint(d){
  if(++opts.colourNodes>opts.limit)throw Error('node limit');
  let clean=false;
  while(!clean){
   clean=true;
   function trim(k,mask){let a=d[k]&mask;if(!a)return false;if(a!==d[k]){d[k]=a;clean=false}return true;}
   for(let i=-1;i<12;i++){
    let lst=i<0?ids:inc[i],lo=i<0?h:bounds[i][0],hi=i<0?h:bounds[i][1],certain=0,possible=0;
    for(const t of lst){if(d[t]===4)certain++;if(d[t]&4)possible++}
    if(certain>hi||possible<lo)return null;
    if(certain===hi)for(const t of lst){if(d[t]!==4&&!trim(t,3))return null;}
    if(possible===lo)for(const t of lst){if((d[t]&4)&&!trim(t,4))return null;}
   }
   for(const [a,b,c] of tri)for(const root of [1,2]){
    if(d[a]===root&&d[b]===root&&!trim(c,7^root))return null;
    if(d[a]===root&&d[c]===root&&!trim(b,7^root))return null;
    if(d[b]===root&&d[c]===root&&!trim(a,7^root))return null;
   }
  }
  let pos=-1,small=4;for(let i=0;i<66;i++){let n=pop[d[i]];if(n>1&&n<small){small=n;pos=i;}}
  if(pos<0)return d;
  for(let v of [1,2,4])if(d[pos]&v){const a=d.slice();a[pos]=v;const got=paint(a);if(got)return got}
  return null;
 }
 return paint(keys);
}
function explore(ctx,opts){const {W,allowed,h}=ctx;
 function walk(d){
  if(++opts.nodes>opts.limit)throw Error('node limit');if(!propagate(ctx,d))return null;
  let pos=-1,best=Infinity;for(let i=0;i<12;i++){if(d[i].length>1&&d[i].length<best){best=d[i].length;pos=i;}}
  if(pos<0){opts.complete++;let m=d.map(b=>b[0]);let answer=finishColour(ctx,m,opts);return answer?{W,u:ctx.u,v:ctx.v,C:ctx.C,holes:h,m,answer}:null}
  for(let a of d[pos]){let child=d.slice();child[pos]=[a];let res=walk(child);if(res)return res;}
  return null;
 }return walk(ctx.domains);
}
function measure(words,from,to,limit){let res=[];for(let id=from;id<to;id++){let found=null;const opt={nodes:0,complete:0,colourNodes:0,limit};let total=0,eligible=0,done=true;try{flags(model(words[id]),c=>{total++;if(!propagate(c,c.domains))return;eligible++;if((found=explore(c,opt)))return false;})}catch(e){if(String(e)!=='Error: node limit')throw e;done=false}res.push({id,total,eligible,done,nodes:opt.nodes,complete:opt.complete,colourNodes:opt.colourNodes,found});}return res}
function verifyKnown(w){
 const [x,y]=w.pair,E=new Set(w.edges),edge=(a,b,c)=>E.has((1<<a)|(1<<b)|(1<<c)),R=Array.from({length:16},(_,i)=>i).filter(v=>v!==x&&v!==y);
 let word='';for(let a=0;a<14;a++)for(let b=a+1;b<14;b++)for(let c=b+1;c<14;c++)word+=edge(R[a],R[b],R[c])?'1':'0';
 const [small,big]=R.map((v,i)=>[v,i]).filter(([v])=>!edge(x,y,v)).map(([,i])=>i);
 const du=w.edges.filter(t=>t>>R[big]&1).length,dv=w.edges.filter(t=>t>>R[small]&1).length;
 let passed=0;flags(model(word),ctx=>{if(ctx.u!==big||ctx.v!==small||ctx.tu!==du-(w.size-269)||ctx.tv!==dv-(w.size-269))return;
 let roots=[x,y];if(!edge(x,R[big],R[small])&&edge(y,R[big],R[small]))roots=[y,x];
 if(ctx.C!==roots.filter(r=>edge(r,R[big],R[small])).length)return;
 const assigned=ctx.W.map(i=>roots.reduce((t,r,b)=>t+(edge(r,R[i],R[big])?1<<b:0)+(edge(r,R[i],R[small])?1<<(b+2):0),0));
 if(!ctx.domains.every((d,i)=>d.includes(assigned[i])))throw Error('actual spoke outside domain');
 if(!propagate(ctx,assigned.map(a=>[a])))throw Error('actual realization excluded');
 const opts={limit:100000,colourNodes:0};
 if(!finishColour(ctx,assigned,opts))throw Error('known paint rejected');
 passed++;},w.size);if(passed!==1)throw Error('actual flag missing');return {target:w.size,q:model(word).q,degree:w.degree,passed};
}
if(require.main===module){
 const fs=require('node:fs'),zlib=require('node:zlib');
 const [wordFile,witnessFile,begin,end]=process.argv.slice(2);
 const raw=fs.readFileSync(wordFile);const words=(wordFile.endsWith('.gz')?zlib.gunzipSync(raw):raw).toString('utf8').trim().split(/\s+/);
 const witness=JSON.parse(fs.readFileSync(witnessFile,'utf8')).order16.find(w=>w.degree===12);
 const regression=verifyKnown(witness), rows=measure(words,+(begin||0),+(end||words.length),10000000);
 console.log(JSON.stringify({regression,rows}));if(rows.some(x=>!x.done))process.exitCode=2;
}
