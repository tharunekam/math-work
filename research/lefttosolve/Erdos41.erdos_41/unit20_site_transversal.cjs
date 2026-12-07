'use strict';
function pop(a){a-=a>>>1&0x55555555;a=(a&0x33333333)+(a>>>2&0x33333333);return ((a+(a>>>4)&0x0f0f0f0f)*0x01010101)>>>24}
function conflicts(row,cap){if(row.length>28)throw Error('mask supports 28 vertices');const types=[[{s:0,m:0}],[],[],[]],out=Array.from({length:cap+1},()=>new Set());
 function add(h,i,s,m){if(h)types[h].push({s,m});if(h<3)for(let j=i;j<row.length;j++)add(h+1,j,s+row[j],m|1<<j)}add(0,0,0,0);
 for(let h=1;h<=3;h++)for(let r=1;r<=h;r++)for(let a of types[h-r])for(let b of types[h]){const d=b.s-a.s;if(d>=0&&d<=r*cap&&d%r===0)out[d/r].add(a.m|b.m)}return out;
}
function minimal(raw){const sorted=[...raw].sort((a,b)=>pop(a)-pop(b)||a-b),edges=[];for(const e of sorted)if(!edges.some(s=>(e&s)===s))edges.push(e);return edges}
function minimize(raw,n){const edges=minimal(raw),failed=new Map();let visits=0,mask=-1;
 function search(active,spent,left){visits++;if(!active.length){mask=spent;return true}if(!left||(failed.get(spent)??-1)>=left)return false;
  let packing=0,used=0;const freq=new Uint16Array(n);for(let e of active){if(!(e&used)){used|=e;if(++packing>left)return false}for(let k=e;k;k&=k-1)freq[31-Math.clz32(k&-k)]++}
  let choice=active[0],width=pop(choice),score=-1;for(let e of active){if(pop(e)>width)break;let v=0;for(let k=e;k;k&=k-1)v+=freq[31-Math.clz32(k&-k)];if(v>score){score=v;choice=e}}
  let xs=[];for(let k=choice;k;k&=k-1)xs.push(k&-k);xs.sort((a,b)=>freq[31-Math.clz32(b)]-freq[31-Math.clz32(a)]);
  for(const b of xs)if(search(active.filter(e=>!(b&e)),spent|b,left-1))return true;failed.set(spent,left);return false;}
 let k=0;for(;k<=n;k++)if(search(edges,0,k))break;if(mask<0||pop(mask)!==k||edges.some(e=>!(e&mask)))throw Error('invalid transversal');return {k,mask,visits,primitiveEdges:edges.length}}
function spectrum(row,cap){const {audit}=require('./unit21_neighborhood_audit.cjs');if(audit(row).energy)throw Error('old collision');const raw=conflicts(row,cap),old=new Set(row),histogram=[],scores=[],witnesses=[],nodes=[],edgeCounts=[];
 for(let x=0;x<=cap;x++){if(old.has(x)){scores.push(null);witnesses.push(null);nodes.push(0);edgeCounts.push(0);continue}const t=minimize(raw[x],row.length),a=row.filter((_,i)=>!(t.mask&(1<<i))).concat(x).sort((a,b)=>a-b);
 if(audit(a).energy)throw Error('integral witness failed');scores.push(t.k);witnesses.push(t.mask);nodes.push(t.visits);edgeCounts.push(t.primitiveEdges);histogram[t.k]=(histogram[t.k]||0)+1}
 return {row,cap,histogram,scores,witnesses,nodes,edgeCounts}}
if(typeof module!=='undefined'&&require.main===module){const [cap,row]=process.argv.slice(2);console.log(JSON.stringify(spectrum(row.split(',').map(Number),+cap)))}
if(typeof module!=='undefined')module.exports={pop,conflicts,minimal,minimize,spectrum};
