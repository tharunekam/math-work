'use strict';
function allLevelRanks(K,minN,options={}){
 const mod=(x,n)=>(x%n+n)%n;let F=0,G=1;for(let i=0;i<K+4;i++)[F,G]=[G,F+G];
 const maxCount=2*F-6,link=new Int32Array(maxCount+1),topA=new Int32Array(maxCount+1),topB=new Int32Array(maxCount+1),depth=new Uint8Array(maxCount+1),pure=new Uint8Array(maxCount+1);
 const rows=[],rowIds=new Map(),blocks=1000000;let height=1,count=0;
 function add(A,r){if(r>K)return;let [a,b,c,d]=A;if(c<0||!c&&d<0){a=-a;b=-b;c=-c;d=-d;}
  height=Math.max(height,Math.abs(c),Math.abs(d));if(height>=blocks/2)throw Error('row encoding');
  const key=c*blocks+d+blocks/2;let j=rowIds.get(key);if(j===undefined){j=rows.length;rowIds.set(key,j);rows.push([c,d,0]);}
  const id=++count;topA[id]=a;topB[id]=b;depth[id]=r;pure[id]=Number(c===0);link[id]=rows[j][2];rows[j][2]=id;
 }
 const S=([a,b,c,d])=>[b,-a,d,-c],T=([a,b,c,d],s)=>[a,b+s*a,c,d+s*c];
 function visit(A,r,s){if(r>=K)return;const x=T(A,s),y=S(x);add(x,r+1);add(y,r+2);visit(x,r+1,s);
  if(r+2>K)return;const z=T(y,s),w=S(z);add(w,r+2);add(z,r+3);visit(w,r+2,-s);}
 const I=[1,0,0,1];add(I,0);add(S(I),1);visit(I,0,1);visit(I,0,-1);if(count!==maxCount)throw Error('group order');
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),slope=Math.floor(2*height/minN),classes=new Map();let rowMatches=0,matrixComparisons=0;
 for(let u=0;u<=slope;u++)for(let v=-slope;v<=slope;v++){if(!u&&v<1||gcd(u,v)!==1)continue;
  if(options.directionRange&&(u<options.directionRange[0]||u>options.directionRange[1]))continue;
  const buckets=new Map(),delta=(u||v)*minN;
  for(let i=0;i<rows.length;i++){const [x,y]=rows[i];for(const sign of [1,-1]){
   const key=sign*(u*y-v*x),p=sign*(u?x:y),e=sign*(i+1);let bucket=buckets.get(key);
   if(!bucket){bucket=[];buckets.set(key,bucket);}bucket.push([p,e]);
  }}
  for(const bucket of buckets.values()){
   if(bucket.length<2)continue;bucket.sort((a,b)=>a[0]-b[0]);const last=bucket[bucket.length-1][0];let start=0;
   for(let i=0;i<bucket.length;i++){
    const [p,entry]=bucket[i];if(last-p<delta)break;while(bucket[start][0]<p+delta)start++;
    const sign=Math.sign(entry),x=rows[Math.abs(entry)-1];
    for(let j=start;j<bucket.length;j++){
     const [q,other]=bucket[j],side=Math.sign(other),y=rows[Math.abs(other)-1],gap=(q-p)/(u||v);
     if(!Number.isInteger(gap))throw Error('nonprimitive difference');
     for(let f=1;f*minN<=gap;f++){if(gap%f)continue;const n=gap/f;rowMatches++;
      for(let a=x[2];a;a=link[a])for(let b=y[2];b;b=link[b]){
       matrixComparisons++;if((sign*topA[a]-side*topA[b])%n||(sign*topB[a]-side*topB[b])%n)continue;
       if(a===b)throw Error('unimodular row cannot equal its negative at these moduli');
       if(options.onMatch)options.onMatch(n,[topA[a],topB[a],x[0],x[1],depth[a],pure[a]],[topA[b],topB[b],y[0],y[1],depth[b],pure[b]]);
       let sets=classes.get(n);if(!sets){sets=new Map();classes.set(n,sets);}
       const pack=s=>((mod(s*topA[a],n)*n+mod(s*topB[a],n))*n+mod(s*x[0],n))*n+mod(s*x[1],n);
       const key=Math.min(pack(1),pack(-1));if(!Number.isSafeInteger(key))throw Error('matrix encoding');
       if(!sets.has(key))sets.set(key,new Set());const cl=sets.get(key);cl.add(a);cl.add(b);
      }
     }
    }
   }
  }
 }
 const levels=[...classes].sort((a,b)=>a[0]-b[0]).map(([n,M])=>{
  const layer=[];for(let r=24;r<=K;r++){let cumulativeProjective=0,cumulativeSigned=0,largest=1,boundaryPure=0,atMinimum={};
   for(const ids of M.values()){const current=[...ids].filter(id=>depth[id]<=r);if(current.length<2)continue;
    const boundary=current.filter(id=>pure[id]&&depth[id]>=r-1).length;
    cumulativeProjective+=current.length-1;cumulativeSigned+=2*(current.length-1)-boundary;boundaryPure+=boundary;
    largest=Math.max(current.length,largest);atMinimum[current.length]=(atMinimum[current.length]||0)+1;
   }
   layer.push({r,cumulativeProjective,cumulativeSigned,boundaryPure,largest,classes:atMinimum});
  }return {n,layer};
 });return {K,minN,projectiveHalfBall:count,primitiveRows:rows.length,rowHeight:height,rowMatches,matrixComparisons,levels};
}

function physicalSignedPrefix(n,radius){
 const size=n*n*n*n;if(!Number.isSafeInteger(size))throw Error('packing bound');const pack=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 let current=[pack(1,0,0,1)],seen=new Set(current),sizes=[1];const neg=x=>x?n-x:0,plus=(x,y)=>x+y>=n?x+y-n:x+y,minus=(x,y)=>x<y?x-y+n:x-y;
 for(let r=1;r<=radius;r++){
  const out=[];for(const key of current){let t=key;const d=t%n;t=(t-d)/n;const c=t%n;t=(t-c)/n;const b=t%n,a=(t-b)/n;
   const targets=[pack(b,neg(a),d,neg(c)),pack(neg(b),a,neg(d),c),pack(a,plus(b,a),c,plus(d,c)),pack(a,minus(b,a),c,minus(d,c))];
   for(const v of targets)if(!seen.has(v)){seen.add(v);out.push(v);}
  }current=out;sizes.push(out.length);
 }return {n,sizes,seen:seen.size};
}

function fibonacci(r){let a=0,b=1;for(let i=0;i<r;i++)[a,b]=[b,a+b];return a;}
function verify(){
 const q=allLevelRanks(27,1341),ranks=q.levels.map(({n,layer})=>[n,...layer.slice(1).map((v,i)=>4*fibonacci(v.r+2)-(v.cumulativeSigned-layer[i].cumulativeSigned)),layer[3].largest]);
 if(ranks.length!==791||q.projectiveHalfBall!==2692532)throw Error('incomplete census');
 const physical=[];for(const n of [1440,1839,2269,2048]){
  const v=physicalSignedPrefix(n,27),r=ranks.find(x=>x[0]===n);
  if(!r||v.sizes.slice(25).some((h,j)=>h!==r[j+1]))throw Error('independent original signed BFS');
  physical.push(v);
 }
 return {ranks,physical,totals:{projectiveWords:q.projectiveHalfBall,rows:q.primitiveRows,rowHeight:q.rowHeight,rowMatches:q.rowMatches,matrixComparisons:q.matrixComparisons}};
}
if(require.main===module){const s=verify();if(process.argv.includes('--csv'))console.log(['n,g25,g26,g27,largest_projective_fiber',...s.ranks.map(x=>x.join(','))].join('\n'));else console.log(JSON.stringify(s));}
module.exports={verify,allLevelRanks,physicalSignedPrefix};
