'use strict';
function completeSites(base,target,visit=()=>{},partial=()=>{}) {
  if(!base.length||base[0]!==0||target<base.length||base.some((x,i)=>!Number.isInteger(x)||i&&x<=base[i-1]))throw Error('invalid increasing normalized root');
  const cap=target**3, floor=BigInt(cap), pool=(1n<<(floor+1n))-1n, depth=target-base.length;
  const power=x=>1n<<BigInt(x);
  function tripleCount(a){let s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++)s.add(a[i]+a[j]+a[k]);return s.size}
  if(tripleCount(base)!==base.length*(base.length+1)*(base.length+2)/6)throw Error('base violates B3');
  let all=0n,pairs=0n,triples=0n;
  for(const v of base){all|=power(v);pairs|=all<<BigInt(v);triples|=pairs<<BigInt(v)}
  const frontier=Array(depth+1).fill(0), tried=Array(depth).fill(0),rows=[];
  function dfs(old,last,oldBits,two,three,rem){
    frontier[depth-rem]++;
    if(rem===1&&!old.some((v,j)=>v>(j+1)**3))partial(old);
    if(!rem){if(tripleCount(old)!==target*(target+1)*(target+2)/6||old.some((v,j)=>v>(j+1)**3))throw Error('invalid leaf');rows.push(old);visit(old);return}
    let firstShift=0n,one=0n;
    for(const a of old)firstShift|=three>>BigInt(a);
    for(const a of old)one|=firstShift>>BigInt(a);
    let available=pool & ~(one|oldBits);
    available=(available>>BigInt(last+1))<<BigInt(last+1);
    for(let low=last+1;low<=cap;low+=32){
      let block=Number((available>>BigInt(low))&4294967295n)>>>0;
      while(block){
        const x=low+31-Math.clz32((block&-block)>>>0);block=(block&(block-1))>>>0;
        if((firstShift>>BigInt(2*x)&1n)!==0n||(three>>BigInt(3*x)&1n)!==0n)continue;
        let k=0;while(k<old.length&&old[k]<x)k++;
        if(x>(k+1)**3)continue;
        const next=old.slice(0,k).concat(x,old.slice(k));
        if(next.some((v,j)=>v>(j+1+(v>x?rem-1:0))**3))continue;
        tried[depth-rem]++;
        const b=BigInt(x),items=oldBits|power(x),p=two|(items<<b);
        dfs(next,x,items,p,three|(p<<b),rem-1);
      }
    }
  }
  if(!base.some((v,j)=>v>(j+1+depth)**3))dfs(base,0,all,pairs,triples,depth);
  return {base,target,frontier,tried,rows};
}
if(typeof module!=='undefined'&&require.main===module){const [target,row]=process.argv.slice(2);console.log(JSON.stringify(completeSites(row.split(',').map(Number),+target),null,2));}
if(typeof module!=='undefined')module.exports={completeSites};
