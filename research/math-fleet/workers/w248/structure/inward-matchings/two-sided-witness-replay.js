function matchWitness(n,d) {
const mod=x=>(x%n+n)%n, key=q=>q.reduce((a,v)=>a*n+v,0), mat=[ [1,0,0,1] ],index=new Map([[key(mat[0]),0]]),height=[0],adj=[];
function around([a,b,c,e]){return [[b,mod(-a),e,mod(-c)],[mod(-b),a,mod(-e),c],[a,mod(a+b),c,mod(c+e)],[a,mod(b-a),c,mod(e-c)],[mod(-c),mod(-e),a,b],[c,e,mod(-a),mod(-b)],[mod(a+c),mod(b+e),c,e],[mod(a-c),mod(b-e),c,e]];}
for(let i=0;i<mat.length;i++) {
  let nb=around(mat[i]);
  for(let k=0;k<4;k++){let x=key(nb[k]);if(!index.has(x)){index.set(x,mat.length);mat.push(nb[k]);height.push(height[i]+1);}}
}
for(let q of mat)adj.push([...new Set(around(q).map(m=>index.get(key(m))))]);
let X=mat.flatMap((_,i)=>height[i]===d+1?[i]:[]),Y=mat.flatMap((_,i)=>height[i]===d?[i]:[]);
const pred=new Map(X.map(i=>[i,adj[i].filter(j=>height[j]===d)])),mate=new Int32Array(mat.length).fill(-1);
function augment(u,seen){for(let j of pred.get(u)){if(seen.has(j))continue;seen.add(j);if(mate[j]===-1||augment(mate[j],seen)){mate[j]=u;mate[u]=j;return true;}}return false;}
let m=0;
for(let u of X)if(augment(u,new Set))m++;
let best=null;
function improve(arr){let cur=new Set(arr),mult=new Map();for(let i of cur)for(let j of pred.get(i))mult.set(j,(mult.get(j)??0)+1);let changed=true;while(changed){changed=false;for(let i of cur){let gone=pred.get(i).filter(j=>mult.get(j)===1).length;if(cur.size-1<=mult.size-gone)continue;cur.delete(i);for(let j of pred.get(i))if(mult.get(j)===1)mult.delete(j);else mult.set(j,mult.get(j)-1);changed=true;}}return {upper:[...cur],lower:[...mult.keys()]};}
for(let root of X)if(mate[root]===-1){let a=[root],ys=new Set(),xs=new Set(a);for(let t=0;t<a.length;t++)for(let j of pred.get(a[t]))if(!ys.has(j)){ys.add(j);let u=mate[j];if(u<0)throw Error('nonmaximum');if(!xs.has(u)){xs.add(u);a.push(u);}}if(a.length<=ys.size)throw Error('not a witness');let r=improve(a);if(!best||r.upper.length<best.upper.length)best=r;}
if(best&&best.upper.length<80)best={upper:best.upper.map(i=>mat[i]),lower:best.lower.map(i=>mat[i]),incidence:best.upper.map(i=>pred.get(i).map(x=>best.lower.indexOf(x)))};
return {n,d,upper:X.length,lower:Y.length,matched:m,witness:best};}
for(const [n,d] of [[14,10],[19,13],[21,13]]) console.log(JSON.stringify(matchWitness(n,d)));
