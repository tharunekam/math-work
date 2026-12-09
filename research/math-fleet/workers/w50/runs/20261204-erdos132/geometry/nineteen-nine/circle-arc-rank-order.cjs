'use strict';
const {impossible}=require('./positive-rank-cone.cjs');
function poseOK(arcs,v,k){
 const eq=[],strict=[],seen=new Set();for(let i=1;i<v.length;i++)for(let j=0;j<i;j++){let sign=0,ident=false;if(v[i]===v[j]&&!(v[i]&(v[i]-1)))ident=true;else if(hi(v[j])<lo(v[i]))sign=1;else if(hi(v[i])<lo(v[j]))sign=-1;else continue;const a=arcs[i],b=arcs[j];const row=Array.from({length:k},(_,l)=>(ident?1:sign)*(((a>>l)&1)-((b>>l)&1)));if(!ident&&row.every(x=>x>=0))continue;const tag=(ident?'eq':'s')+row.join(',');if(!seen.has(tag)){seen.add(tag);(ident?eq:strict).push(row);}}
 if(!eq.length)return true;for(let i=0;i<k;i++)strict.push(Array.from({length:k},(_,l)=>+(i===l)));
 function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const d=a%b;a=b;b=d;}return a;}
 const piv=[];let m=0;for(let j=0;j<k;j++){const t=eq.findIndex((r,i)=>i>=m&&r[j]);if(t<0)continue;[eq[m],eq[t]]=[eq[t],eq[m]];const p=eq[m],a=p[j];function change(v){if(!v[j])return v;const b=v[j],r=v.map((x,i)=>Math.sign(a)*(a*x-b*p[i]));if(r.some(x=>Math.abs(x)>2**23))throw Error('angular row growth');const g=r.reduce(gcd,0);return g>1?r.map(x=>x/g):r;}
 for(let i=0;i<eq.length;i++)if(i!==m)eq[i]=change(eq[i]);for(let i=0;i<strict.length;i++)strict[i]=change(strict[i]);piv.push(j);m++;}
 if(m===k)return false;const free=Array.from({length:k},(_,i)=>i).filter(i=>!piv.includes(i));const rows=strict.map(r=>free.map(i=>r[i]));return !impossible(rows,free.length,35);
}

const lo=m=>32-Math.clz32(m&-m),hi=m=>32-Math.clz32(m);
function circleCells(k){const eid=Array.from({length:k},()=>[]),pairs=[];for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){eid[i][j]=eid[j][i]=pairs.length;pairs.push([i,j]);}
 const cells=[],seen=new Set();for(let half=1;half<=k;half++){function visit(seq,a,b){if(seq.length<k){if(a<half)visit([...seq,a],a+1,b);if(b<k)visit([...seq,b],a,b+1);return;}const pos=Array(k);seq.forEach((i,j)=>pos[i]=j);const ar=pairs.map(([i,j],e)=>{const major=i<half&&j>=half&&pos[i]<pos[j],[x,y]=major?[j,i]:[i,j],len=(y-x+k)%k;return {e,x,y,len};}).sort((a,b)=>a.len-b.len);const pred=ar.filter(r=>r.len>1).map(({x,y,e})=>[e,eid[(x+1)%k][y],eid[x][(y+k-1)%k]]);const tag=pred.join('|');if(!seen.has(tag)){seen.add(tag);const arcs=Array(pairs.length);for(const {e,x,len}of ar){let b=0;for(let t=0;t<len;t++)b|=1<<((x+t)%k);arcs[e]=b;}cells.push({pred,arcs});}}visit([0],1,half);}
 return {pairs,cells};
}
function circlesGrade(n,K=9,minPins=6,linear=true){const id=Array.from({length:n},()=>[]);let h=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=h++;
 const types=new Map(),masks=new Map(),cache=new Map(),full=(1<<K)-1;
 function layout(mask){if(masks.has(mask))return masks.get(mask);const pins=Array.from({length:n},(_,i)=>i).filter(i=>mask>>i&1),count=pins.length;if(count<minPins)return null;if(!types.has(count))types.set(count,circleCells(count));const {pairs,cells}=types.get(count),edges=pairs.map(([i,j])=>id[pins[i]][pins[j]]);const out={edges,cells,count};masks.set(mask,out);return out;}
 return (d,circles)=>{let changed=false;for(const mask of circles){const q=layout(mask);if(!q)continue;const {edges,cells,count}=q,old=edges.map(e=>d[e]),key=old.join(',');let allowed=cache.get(key);
  if(!allowed){allowed=new Uint16Array(old.length);const enough=linear&&count>=6&&old.filter(x=>!(x&(x-1))).length>=count;for(const {pred,arcs} of cells){const v=Uint16Array.from(old);let valid=true;for(const [e,a,b]of pred){v[e]&=full&~((1<<Math.max(lo(v[a]),lo(v[b])))-1);if(!v[e]){valid=false;break;}}if(!valid)continue;for(let j=pred.length-1;j>=0;j--){const [e,a,b]=pred[j],sub=(1<<(hi(v[e])-1))-1;v[a]&=sub;v[b]&=sub;if(!v[a]||!v[b]){valid=false;break;}}if(valid&&enough)valid=poseOK(arcs,v,count);if(valid)for(let e=0;e<v.length;e++)allowed[e]|=v[e];}if(cache.size<60000)cache.set(key,allowed);}
  if(!allowed[0])return {ok:false,rule:'circular-arc-orders'};for(let i=0;i<edges.length;i++)if(d[edges[i]]!==allowed[i]){d[edges[i]]=allowed[i];changed=true;}
 }return {ok:true,changed};};
}
module.exports={circleCells,circlesGrade};