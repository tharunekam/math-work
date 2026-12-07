'use strict';
// A positive cross product selects one of each pair of simultaneously negated rows.
function exactSignedLayerLoss(K,minN,maxN){
 let F=0,G=1;for(let i=0;i<K+4;i++)[F,G]=[G,F+G];const maxCount=2*F-6;
 const link=new Int32Array(maxCount+1),topA=new Int16Array(maxCount+1),topB=new Int16Array(maxCount+1),depth=new Uint8Array(maxCount+1);
 let a=0,b=1;for(let i=0;i<=K;i++)[a,b]=[b,a+b];const rowCapacity=2*a;
 const cx=new Int16Array(rowCapacity+1),cy=new Int16Array(rowCapacity+1),first=new Int32Array(rowCapacity+1),rowBits=2**Math.ceil(Math.log2((rowCapacity+1)/0.76));
 let rowIds=new Int32Array(rowBits);
 let count=0,nRows=0,height=0;
 function add(A,r){if(r>K)return;let [a,b,c,d]=A;if(c<0||!c&&d<0){a=-a;b=-b;c=-c;d=-d;}
  height=Math.max(height,Math.abs(c),Math.abs(d));if(Math.max(Math.abs(a),Math.abs(b),Math.abs(c),Math.abs(d))>32767)throw Error('row encoding');
  let key=c*65536+d+32768;key=Math.imul(key^(key>>>16),0x85ebca6b);key=Math.imul(key^(key>>>13),0xc2b2ae35);let slot=(key^(key>>>16))&(rowBits-1),j;
  while((j=rowIds[slot])!==0&&(cx[j]!==c||cy[j]!==d))slot=(slot+1)&(rowBits-1);
  if(!j){j=++nRows;rowIds[slot]=j;cx[j]=c;cy[j]=d;}
  const id=++count;topA[id]=a;topB[id]=b;depth[id]=r;link[id]=first[j];first[j]=id;
 }
 const S=([a,b,c,d])=>[b,-a,d,-c],T=([a,b,c,d],s)=>[a,b+s*a,c,d+s*c];
 function visit(A,r,s){if(r>=K)return;const x=T(A,s),y=S(x);add(x,r+1);add(y,r+2);visit(x,r+1,s);
  if(r+2>K)return;const z=T(y,s),w=S(z);add(w,r+2);add(z,r+3);visit(w,r+2,-s);}
 const I=[1,0,0,1];add(I,0);add(S(I),1);visit(I,0,1);visit(I,0,-1);if(count!==maxCount)throw Error('integral ball');
 if(nRows!==rowCapacity)throw Error('primitive row count');
 rowIds=null;const slope=Math.floor(2*height/minN),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),levels=new Map();
 const mod=(a,n)=>(a%n+n)%n,divisors=Array.from({length:2*height+1},()=>[]);
 for(let n=minN;n<=2*height;n++){if(n>maxN)continue;for(let gap=n;gap<=2*height;gap+=n)divisors[gap].push(n); }
 function order(axis){const bins=new Uint32Array(2*height+1),out=new Int32Array(2*nRows);
  for(let i=1;i<=nRows;i++){bins[height+axis[i]]++;bins[height-axis[i]]++;}
  let head=0;for(let i=0;i<bins.length;i++){const t=bins[i];bins[i]=head;head+=t;}
  for(let i=1;i<=nRows;i++){out[bins[height+axis[i]]++]=i;out[bins[height-axis[i]]++]=-i;}return out;
 }
 function record(n,a,b,x,y,relative){let v=levels.get(n);if(!v){v={seen:new Set(),loss:new Float64Array(K+1)};levels.set(n,v);}
   for(const s of [1,-1]){const t=s*relative,p=depth[a]+(s<0&&cx[x]===0?2:0),q=depth[b]+(t<0&&cx[y]===0?2:0),loseA=p>q||p===q&&a>b;
    const r=loseA?p:q;if(r>K)continue;const id=2*(loseA?a:b)+Number((loseA?s:t)<0);
    if(!v.seen.has(id)){v.seen.add(id);v.loss[r]++;}
   }}

 let rowMatches=0,matrixComparisons=0;const dirs=[];
 for(let u=0;u<=slope;u++)if(u>=0)for(let v=-slope;v<=slope;v++)if((u||v>0)&&gcd(u,v)===1)dirs.push([u,v]);
 const byX=dirs.some(z=>z[0])?order(cx):null,byY=dirs.some(z=>!z[0])?order(cy):null;
 const sorted=new Int32Array(2*nRows),position=new Int32Array(2*nRows);
 for(const [u,v] of dirs){const scale=u||v,delta=scale*minN,ax=u?cx:cy,raw=u?byX:byY;
  const bins=new Uint32Array(height*(Math.abs(u)+Math.abs(v))+2);
  for(const z of raw){const i=Math.abs(z),k=Math.sign(z)*(u*cy[i]-v*cx[i]);if(k>0)bins[k]++;}
  let head=0;for(let k=0;k<bins.length;k++){const h=bins[k];bins[k]=head;head+=h;}
  for(const z of raw){const i=Math.abs(z),s=Math.sign(z),k=s*(u*cy[i]-v*cx[i]);if(k<=0)continue;
   const off=bins[k]++;sorted[off]=z;position[off]=s*ax[i];}
  for(let k=1;k<bins.length;k++){const low=bins[k-1],end=bins[k];if(end-low<2)continue;
   const last=position[end-1];let start=low;
   for(let i=low;i<end;i++){const p=position[i],threshold=p+delta;if(last<threshold)break;
    while(position[start]<threshold)start++;const z=sorted[i],x=Math.abs(z),sign=z>0?1:-1;
    for(let j=start;j<end;j++){const gap=(position[j]-p)/scale,ds=divisors[gap];
     if(!ds)throw Error('primitive gap');const zz=sorted[j],y=Math.abs(zz),relative=sign*(zz>0?1:-1);
     for(const n of ds){rowMatches++;for(let a=first[x];a;a=link[a]){const t=topA[a],w=topB[a];
      for(let b=first[y];b;b=link[b]){matrixComparisons++;if((t-relative*topA[b])%n||(w-relative*topB[b])%n)continue;
       if(a===b)throw Error('unimodular sign');record(n,a,b,x,y,relative);}
     }}
    }
   }
  }
 }
 const rows=[...levels].sort((a,b)=>a[0]-b[0]).map(([n,a])=>[n,[...a.loss].map((v,i)=>[i,v]).filter(t=>t[1])]);
 return {K,minN,maxN,projectiveHalfBall:count,primitiveRows:nRows,rowHeight:height,rowMatches,matrixComparisons,directions:dirs,levels:rows};
}
module.exports={exactSignedLayerLoss};
