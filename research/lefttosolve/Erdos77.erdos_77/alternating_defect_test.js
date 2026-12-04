function run(){
 const E=[0,1,2,3,6,7,8,10,12,13,16],U=[4,5,9,11,14,15],T=[0,1,3,7,10,6],W=[2,4,5,8,9,11,12,13,14,15,16],h=E.length,t=W.length,n=h+t;
 const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)};
 const pc=x=>{let c=0;while(x){x&=x-1;c++}return c};
 function* comb(xs,k,i=0,a=[]){if(k===0){yield a;return}for(let j=i;j<=xs.length-k;j++)yield* comb(xs,k-1,j+1,[...a,xs[j]])}
 const all=x=>Array.from({length:x},(_,i)=>i),vars=all(h*t);
 const endpointMask=v=>(1<<Math.floor(v/t))|(1<<(h+v%t));
 const clauses=[];
 function add(v,w,c){clauses.push({v,w,c:+c,mask:endpointMask(v)|endpointMask(w)})}
 for(let e=0;e<h;e++)for(const [w,x] of comb(all(t),2)){let c=red(W[w],W[x]);if(U.some((u,i)=>red(E[e],u)===c&&red(W[w],T[i])===c&&red(W[x],T[i])===c))add(e*t+w,e*t+x,c)}
 for(let w=0;w<t;w++)for(const [e,x] of comb(all(h),2)){let c=red(E[e],E[x]);if(U.some((u,i)=>red(W[w],T[i])===c&&red(E[e],u)===c&&red(E[x],u)===c))add(e*t+w,x*t+w,c)}
 function active(mask){return clauses.filter(x=>(x.mask&mask)===x.mask)}
 function sat(mask){
  const a=active(mask),adj=Array.from({length:2*h*t},()=>[]),rev=Array.from({length:2*h*t},()=>[]);
  for(const {v,w,c} of a){let p=2*v+c,q=2*w+c;for(const [x,y] of [[p,q^1],[q,p^1]]){adj[x].push(y);rev[y].push(x)}}
  const seen=new Set(),order=[],cc=Array(2*h*t).fill(-1);
  function dfs(x){seen.add(x);for(const y of adj[x])if(!seen.has(y))dfs(y);order.push(x)}
  function rdfs(x,c){cc[x]=c;for(const y of rev[x])if(cc[y]<0)rdfs(y,c)}
  for(let i=0;i<cc.length;i++)if(!seen.has(i))dfs(i);for(const i of order.reverse())if(cc[i]<0)rdfs(i,i);
  return vars.every(v=>cc[2*v]!==cc[2*v+1]);
 }
 function triangleWitness(mask){
  const a=active(mask),edge=new Map(),neighbors=new Map();
  for(const {v,w,c} of a){edge.set(v+":"+w,c);edge.set(w+":"+v,c);if(!neighbors.has(v))neighbors.set(v,[]);if(!neighbors.has(w))neighbors.set(w,[]);neighbors.get(v).push([w,c]);neighbors.get(w).push([v,c])}
  const force=new Map();
  for(const [v,nb] of neighbors)for(const [[w,c],[x,d]] of comb(nb,2)){if(c===d&&edge.get(w+":"+x)===(c^1)){let key=2*v+(c^1);if(!force.has(key))force.set(key,{v,forced:c^1,w,x})}}
  for(const {v,w,c} of a){let f=force.get(2*v+c),g=force.get(2*w+c);if(f&&g)return {forced_pair:[v,w],forbidden_color:c,triangles:[f,g]}}
  return null;
 }
 const full=(1<<n)-1,results=[];
 for(const z of [950453,958613,954548,962708]){
  const available=all(n).filter(i=>!(z&(1<<i)));let mins=[],k=0,checks=0;
  for(k=1;k<=available.length;k++){for(const set of comb(available,k)){const mask=set.reduce((m,i)=>m|(1<<i),0);checks++;if(!sat(mask))mins.push(mask)}if(mins.length)break}
  const tw=mins.map(mask=>({mask,witness:triangleWitness(mask)})).filter(x=>x.witness);
  assert(k===5&&tw.length>0,"five-endpoint binary defect certificate");
  results.push({cover:z,min_binary_support:k,min_support_count:mins.length,checked_supports:checks,triangle_defect_supports:tw.length,example:tw[0],endpoint_labels:all(n).filter(i=>tw[0].mask&(1<<i)).map(i=>i<h?["old",E[i]]:["new",W[i-h]])});
 }
 assert(results.map(x=>x.min_support_count).join(",")==="7,7,5,5","independent count");
 return {binary_clauses:clauses.length,results};
}
console.log(JSON.stringify(run(), null, 2));
