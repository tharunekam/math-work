'use strict';
module.exports=function energyDag(n,L,prefix=[]){
 if(n<2||L<0||L>120||!Number.isSafeInteger(L)||prefix.some((j,i)=>!Number.isSafeInteger(j)||j<1||j>=n||prefix.indexOf(j)!==i))throw Error('invalid energy domain');
 const m=n-1,r=Math.floor(Math.sqrt(L)),w=2*r+1,top=1<<(w-1),bits=(1<<w)-1;
 let mask=0;for(let j=0;j<w;j++)if(1-r+j<1||1-r+j>m)mask|=1<<j;
 let keys=[mask*(L+1)],layers=[];
 for(let i=1;i<=m;i++){const ns=[],ids=new Map(),edges=[],starts=[];for(let q=0;q<keys.length;q++){const key=keys[q],en=key%(L+1),used=(key-en)/(L+1);for(let j=Math.max(1,i-r);j<=Math.min(m,i+r);j++){if(i<=prefix.length&&j!==prefix[i-1])continue;const diff=j-i,ne=en+diff*diff,b=1<<(diff+r);if(ne>L||used&b||!((used|b)&1))continue;const k=(((used|b)>>1)|(i+1+r>m?top:0))*(L+1)+ne;let u=ids.get(k);if(u===undefined){u=ns.length;ids.set(k,u);ns.push(k);}edges.push(q,u,j);}}layers.push({edges,len:ns.length,old:keys.length});keys=ns;}
 const final=keys.indexOf(bits*(L+1)+L);if(final<0)return {count:0n};let oldMap=new Int32Array(keys.length).fill(-1);oldMap[final]=0;let oldLen=1;
 for(let i=layers.length-1;i>=0;i--){const orig=layers[i],M=new Int32Array(orig.old).fill(-1),E=[];let k=0;for(let j=0;j<orig.edges.length;j+=3){const a=orig.edges[j],b=oldMap[orig.edges[j+1]],f=orig.edges[j+2];if(b<0)continue;if(M[a]<0)M[a]=k++;E.push(M[a],b,f);}layers[i]={E:Int32Array.from(E),from:k,to:oldLen};oldMap=M;oldLen=k;}
 if(oldLen!==1)throw Error('multiple starts');
 let counts=[1n];for(const s of layers){const nx=Array(s.to).fill(0n);for(let k=0;k<s.E.length;k+=3)nx[s.E[k+1]]+=counts[s.E[k]];counts=nx;}
 function minCost(cost,base=0,exact=true){let scores=Float64Array.of(base);const parents=[],labels=[];if(exact&&!Number.isSafeInteger(base))throw Error('base');for(let i=0;i<m;i++){const s=layers[i],next=new Float64Array(s.to).fill(Infinity),P=new Int32Array(s.to),J=new Int16Array(s.to),row=cost[i+1];for(let j=0;j<s.E.length;j+=3){const a=s.E[j],b=s.E[j+1],c=s.E[j+2],v=scores[a]+row[c];if(exact&&!Number.isSafeInteger(v))throw Error('inexact cost');if(v<next[b]){next[b]=v;P[b]=a;J[b]=c;}}parents.push(P);labels.push(J);scores=next;}const f=Array(n).fill(0);let site=0;for(let i=m-1;i>=0;i--){f[i+1]=labels[i][site];site=parents[i][site];}if(new Set(f).size!==n||f.reduce((s,j,i)=>s+(i-j)**2,0)!==L||prefix.some((x,i)=>f[i+1]!==x))throw Error('recovery');return {value:scores[0],f};}
 return {count:counts[0],edges:layers.reduce((v,s)=>v+s.E.length/3,0),minCost};
};
