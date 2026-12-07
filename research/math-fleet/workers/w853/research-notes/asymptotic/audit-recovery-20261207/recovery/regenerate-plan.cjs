'use strict';
// Reconstruct an independently checkable rectangle plan when a discovery stream is unavailable.
const fs=require('fs'),path=require('path'),Module=require('module');
const n=Number(process.argv[2]),root=path.resolve(process.argv[3]),out=process.argv[4];
const meta={61:[63,2200,1192850],65:[66,2300,1192728],67:[69,2049,1192675]};
if(!meta[n])throw Error('group');
const [last,start,goal]=meta[n],fname=path.join(root,'cutoff-'+n+'-medium.js');
const m=new Module(fname,module);m.filename=fname;m.paths=Module._nodeModulePaths(root);
m._compile(fs.readFileSync(fname,'utf8')+'\nmodule.exports._search={cell,q,le};',fname);
const {cell,q,le}=m.exports._search;const {pricesForVariance}=require(path.join(root,'raw-variance-assignment'));
const cuts=[start,2600,3200,4000,4800,5400],shelves=[];
for(let j=0;j+1<cuts.length;j++){
 const base=cuts[j],top=cuts[j+1],prices=Array.from({length:last-n+1},(_,i)=>pricesForVariance(n+i,base,top)),br=prices[0].breaks,cells=[];
 if(!prices.every(v=>v.breaks.join(',')===br.join(',')))throw Error('breaks');let end=1;while(br[end]*10000<Math.max(...prices.map(v=>v.maxVariance)))end++;
 function slice(a,b,i,j){
  const raw=Math.min(...prices.map(v=>Math.min(...v.raw.slice(i+1,j+1))));
  for(const k of [12,10,13,14]){
   const z=cell(n,k,q(64573663,1000000000),q(a,100000),q(b,100000),q(br[i],100),q(br[j],100),q(raw,1000000)).endpoint;
   if(le(q(goal,1000000),z)){cells.push([a,b,br[i],br[j],k]);return;}
  }
  if((b-a>32 && (j-i<=2 || (b-a)/(top-base)>(j-i)/end)) || j-i===1){
    if(b-a===1)throw Error('unresolved '+[a,b,br[i],br[j]]);
    const mid=(a+b)>>1;slice(a,mid,i,j);slice(mid,b,i,j);
  }else{const mid=(i+j)>>1;slice(a,b,i,mid);slice(a,b,mid,j);}
 }
 slice(base,top,0,end);shelves.push({energy:[base,top],cells});console.error(n,'completed',base,top,cells.length);
}
fs.writeFileSync(out,JSON.stringify({first:n,last,start,stop:5400,goalMillionths:goal,shelves})+'\n');
