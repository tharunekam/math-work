import assert from 'node:assert/strict';
function C22mat(){
 const rows=[];for(let a=0;a<=4;a++)for(let b=a;b<=4;b++)for(let c=b;c<=4;c++)for(let d=c;d<=4;d++)for(let e=d;e<=4;e++){const f=12-a-b-c-d-e;if(f<e||f>4)continue;const q=[a,b,c,d,e,f];if(q.reduce((s,x)=>s+x*(x-1)/2,0)===10)rows.push(q);}
 const sets=new Map;function perm(a,cb,left=[],memo=new Set){if(!a.length){cb(left);return;}for(const x of new Set(a)){const i=a.indexOf(x);perm(a.slice(0,i).concat(a.slice(i+1)),cb,[...left,x]);}}
 function canonical(m){const N=3,zz=[];perm([0,1,2],g=>{const v=Array.from({length:6},(_,i)=>g.map(j=>m[j][i]).join('')).sort().join(';');zz.push(v);});return zz.sort()[0];}
 for(const a of rows)for(const b0 of rows)perm(b0,b=>{const c=a.map((x,i)=>6-x-b[i]);if(c.some(x=>x<0||x>4)||c.reduce((s,x)=>s+x*(x-1)/2,0)!==10)return;const key=canonical([a,b,c]);sets.set(key,key.split(';').map(z=>Array.from(z).map(Number)));});return{rows,models:[...sets.values()]};
}
function parity22(b){let z=[],v=[];function rec(i,q){if(i===b.length){if(q===12)z.push(v.slice());return;}for(let s=-b[i];s<=b[i];s+=2){if(q+s*s>12)continue;v.push(s);rec(i+1,q+s*s);v.pop();}}rec(0,0);return z;}
function checkC22Alone(){
 const N=22,ALL=(1<<N)-1,GOOD=ALL^1^(1<<11),indices=Array.from({length:N},(_,i)=>i),rot=(x,k)=>((x<<k)&ALL)|(x>>>(N-k)),sig=m=>Math.min(...indices.map(k=>rot(m,k))),S=[],seen=new Set;
 for(let i=0;i<19;i++)for(let j=i+1;j<20;j++)for(let k=j+1;k<21;k++)for(let h=k+1;h<22;h++){
  const q=[i,j,k,h],m=q.reduce((a,x)=>a|1<<x,0),s=sig(m);if(seen.has(s))continue;seen.add(s);
  const canonical=indices.filter(t=>s>>t&1),ds=new Set;
  for(const x of canonical)for(const y of canonical)if(x>y)ds.add(Math.min(x-y,22-x+y));
  if(ds.size!==6||ds.has(11))continue;
  const d=Array.from({length:10},(_,i)=>i+1).filter(i=>!ds.has(i));
  for(const a of d)for(const b of d)for(const c of d)if(a!==b&&a!==c&&b!==c){const z=d.find(x=>x!==a&&x!==b&&x!==c);S.push({q:canonical,s:a,t:[b,c,z]});}
 }
 const common=Array.from({length:11},()=>Array(11)),patterns=new Map;
 function arrangements(xs,ys){let mask=0;for(const x of xs)for(const y of ys){const v=1<<((y-x+22)%22);if(mask&v)return 0;mask|=v;}const a=sig(mask);if(!patterns.has(a))patterns.set(a,[...new Set(indices.map(i=>rot(a,i)))].filter(z=>!(z&~GOOD)));return a;}
 for(let x=1;x<=10;x++)for(let y=1;y<=10;y++)common[x][y]=arrangements([0,x],[0,y]);
 const Big=new Map;for(const a of S)for(let d=1;d<=10;d++){let k=a.q.join(',')+'/'+d;if(!Big.has(k))Big.set(k,arrangements(a.q,[0,d]));}
 const memo=new Map;
 function tiles(k,small){if(!k||small.includes(0))return false;const sorted=small.slice().sort((a,b)=>a-b),key=[k,...sorted].join(',');if(memo.has(key))return memo.get(key);const all=[k,...sorted].map(s=>patterns.get(s));let ok=false;
  function dfs(mask,left){if(!left.length)return mask===GOOD;const bit=(GOOD^mask)&-(GOOD^mask);for(const i of left){for(const m of all[i])if((m&bit)&&!(m&mask)&&dfs(mask|m,left.filter(j=>j!==i)))return true;}return false;}ok=dfs(0,[0,1,2,3]);memo.set(key,ok);return ok;}
 const out=S.map(()=>[]);for(let i=0;i<S.length;i++){const a=S[i],big=Array.from({length:11},(_,d)=>Big.get(a.q.join(',')+'/'+d));for(let j=0;j<S.length;j++){const b=S[j];if(tiles(big[b.s],a.t.map((d,k)=>common[d][b.t[k]])))out[i].push(j);}}
 const marks=out.map(a=>new Set(a));let triangles=0;for(let i=0;i<S.length;i++)for(let j of out[i])for(let k of out[j])if(marks[k].has(i))triangles++;return{profiles:S.length,orderedPairs:S.length**2,cache:memo.size,arcs:out.reduce((s,x)=>s+x.length,0),closedWalksOfLengthThree:triangles};
}
const matrices=C22mat().models;
assert.equal(matrices.length,5);
const dot=(x,y)=>x.reduce((s,a,i)=>s+a*y[i],0);
const counts=matrices.map(m=>{
 const rows=[0,1,2].map(j=>parity22(m.map(a=>a[j])));
 let count=0;
 for(const a of rows[0])for(const b of rows[1])if(dot(a,b)===0)for(const c of rows[2])if(dot(a,c)===0&&dot(b,c)===0)count++;
 return count;
});
assert.deepEqual(counts,[0,0,0,2496,0]);
assert.deepEqual(matrices[3],[[0,2,4],[2,2,2],[2,2,2],[2,2,2],[2,4,0],[4,0,2]]);
const result=checkC22Alone();
assert.deepEqual(result,{"profiles":1920,"orderedPairs":3686400,"cache":94440,"arcs":5640,"closedWalksOfLengthThree":0});
console.log(JSON.stringify({matrixParityCounts:counts,...result}));
