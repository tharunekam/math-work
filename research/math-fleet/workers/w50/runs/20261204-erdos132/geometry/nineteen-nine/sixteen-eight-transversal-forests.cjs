'use strict';
const {build,signed,eqEdges,kinds,pop,run:preliminary}=require('./sixteen-eight-transversals.cjs');
function halfGraphs(t){
 const list=[],edges=[];for(let i=0;i<t;i++)for(let j=i+1;j<t;j++)edges.push([i,j]);
 for(let z=0;z<(1<<edges.length);z++){const A=Array(t).fill(0);
  for(let i=0;i<edges.length;i++)if(z>>i&1){const [u,v]=edges[i];A[u]|=1<<v;A[v]|=1<<u;}
  if(A.some(x=>!x))continue;const seen=new Set();let ok=true;
  for(let i=0;i<t;i++)if(!seen.has(i)){let nodes=0,twice=0,stack=[i];seen.add(i);
   while(stack.length){const j=stack.pop();nodes++;twice+=pop(A[j]);for(let a=A[j];a;a&=a-1){const k=31-Math.clz32(a&-a);
    if(!seen.has(k)){seen.add(k);stack.push(k);}}}
   if(twice!==2*(nodes-1))ok=false;
  }if(ok)list.push(A);
 }return list;
}
function compatibleGaps(A,S){
 const options=S.map(mask=>{let x=0;for(let j=0;j<10;j++){const opposite=(1<<((j+5)%10))|(1<<((j+6)%10));if(!(mask&~opposite))x|=1<<j;}return x;});
 const half=x=>((x<<5)|(x>>5))&1023,seen=new Set();
 for(let i=0;i<A.length;i++)if(!seen.has(i)){let stack=[[i,0]],possible=1023;seen.add(i);while(stack.length){const [j,par]=stack.pop();possible&=par?half(options[j]):options[j];for(let m=A[j];m;m&=m-1){const k=31-Math.clz32(m&-m);if(!seen.has(k)){seen.add(k);stack.push([k,1-par]);}}}if(!possible)return false;}return true;
}
function whole(H,D,S,I,catalog=null){
 const L=Array(16).fill(0),join=(a,b)=>{L[a]|=1<<b;L[b]|=1<<a;};
 for(let j=0;j<10;j++)if(H>>j&1)join(j,(j+4)%10);
 const all=[...S,...I];for(let i=0;i<6;i++)for(let x=all[i];x;x&=x-1)join(10+i,31-Math.clz32(x&-x));
 for(let i=0;i<D.length;i++)for(let x=D[i]&~((1<<(i+1))-1);x;x&=x-1)join(10+i,10+31-Math.clz32(x&-x));
 if(L.some(a=>pop(a)>=7))return false;
 for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(pop(L[i]&L[j])>2)return false;
 const cache=new Map([[0,true]]);
 function matched(mask){if(cache.has(mask))return cache.get(mask);let best=0,min=17;for(let m=mask;m;m&=m-1){const i=31-Math.clz32(m&-m),v=pop(L[i]&mask);if(!v){cache.set(mask,false);return false;}if(v<min){min=v;best=i;}}
  for(let m=L[best]&mask;m;m&=m-1)if(matched((mask^(1<<best))^(m&-m))){cache.set(mask,true);return true;}cache.set(mask,false);return false;}
 for(const t of signed){const mask=t|64512;let active=0,count=0;for(let m=mask;m;m&=m-1){const i=31-Math.clz32(m&-m);if(L[i]&mask)active|=1<<i;count+=pop(L[i]&mask);}
  if(pop(active)!==8||count>16||!matched(active))return false;
  for(let i=0;i<16;i++)if(active>>i&1)for(let j=i+1;j<16;j++)if((active>>j&1)&&pop(L[i]&L[j]&active)>1)return false;
  if(catalog&&!catalog(L,active))return false;
 }return true;
}
function run(rows=preliminary().rows,catalog=null){
 const dict=build(),forests=Array.from({length:6},(_,n)=>halfGraphs(n)),res=[];
 for(const row of rows){const H=row.H,counts={spokes:0,forest:0,gaps:0,remain:0},models=[];for(const {M} of row.solutions){
  const tag=String.fromCharCode(...signed.map(s=>pop((s&M)|eqEdges.reduce((a,e,k)=>(H>>k&1)&&(s&e)===e?a|e:a,0))-2));
  for(const v of dict.get(tag)){if(v.union&~M)continue;const I=v.k.map(k=>kinds[k]),S=[];
   function rec(lo,seen){if(S.length===v.t){if(seen!==M)return;counts.spokes++;
     for(const D of forests[v.t]){counts.forest++;if(!compatibleGaps(D,S))continue;counts.gaps++;
      if(whole(H,D,S,I,catalog)){counts.remain++;models.push({M,oldNeighbors:[...S,...I],outsideForest:D});}}
     return;}
    for(let k=lo;k<kinds.length;k++)if(!(kinds[k]&~M)){S.push(kinds[k]);rec(k,seen|kinds[k]);S.pop();}
   }rec(0,v.union);
  }}res.push({H,counts,models});
 }return {rows:res};
}
module.exports={run,whole,halfGraphs,compatibleGaps};
if(require.main===module)console.log(JSON.stringify(run()));
