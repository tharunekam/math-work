import { readFileSync } from 'node:fs';
function make(H){const errors=[],out=[];for(const [c,m] of H){if(m!==16)throw Error('other m');const q=c-2;let n=0;while(n*(n-1)/2<q)n++;let loss=n*(n-1)/2-q;if(loss===1){n++;loss=n*(n-1)/2-q;}const bins=Math.floor(n/2),count=Math.floor(loss/2);if(count>bins||bins<4)throw Error('cycle too small');const eid=(a,b)=>Math.min(a,b)+'/'+Math.max(a,b);const merged=new Map;let weight3=loss%2;
for(let i=0;i<count;i++){let j=(i+1)%bins,p=2*i,r=2*j;const pairs=[[[p,r],[p+1,r+1]],[[p,r+1],[p+1,r]]];if(i===0&&weight3)pairs.push([[p,p+1],[r,r+1]]);for(const [[a,b],[s,t]]of pairs){let key='r'+i+'-'+a+'/'+b;for(const e of [eid(a,b),eid(s,t)]){if(merged.has(e))throw Error('color conflict');merged.set(e,key);}}}
const colorMap=new Map;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const id=eid(a,b),key=merged.get(id)||'u'+id;(colorMap.get(key)??(colorMap.set(key,[]),colorMap.get(key))).push([a,b]);}
if(colorMap.size!==q)throw Error('exact colors');const support=new Map;
for(const es of colorMap.values()){if(es.length===1)continue;if(es.length!==2)throw Error('not match');const pts=[...new Set(es.flat())].sort((a,b)=>a-b);if(pts.length!==4||pts[0]%2||pts[1]!==pts[0]+1||pts[2]%2||pts[3]!==pts[2]+1)throw Error('quartet');let key=pts[0]/2+','+pts[2]/2;support.set(key,(support.get(key)||0)+1);}
const deg=Array(bins).fill(0);let threes=0,total=0;
for(const [key,w] of support){const [i,j]=key.split(',').map(Number);if(w!==2&&w!==3)throw Error('weight');threes+=w===3;deg[i]++;deg[j]++;total+=w;}
if(Math.max(...deg)>2||threes>1||total!==loss)throw Error('invalid upper bound');let high=0;
for(let a=0;a<bins;a++)for(let b=a+1;b<bins;b++)for(let d=b+1;d<bins;d++)high=Math.max(high,(support.get(a+','+b)||0)+(support.get(a+','+d)||0)+(support.get(b+','+d)||0));
if(high>5)throw Error('7-vertex cases');for(let t=8;t<=n;t++)if(t*(t-1)/2-t-1<=14)throw Error('large subset');
out.push([c,m,n,count,weight3,loss,high]);}return out;};
const expected=JSON.parse(readFileSync(new URL('weighted-alternative.json',import.meta.url),'utf8'));
const actual=make(expected.map(x=>x.slice(0,2)));
if (JSON.stringify(expected)!==JSON.stringify(actual)) throw Error('weighted graph mismatch');
console.log('weighted graph edge-color maps checked:',actual.length);
