function rankCert(){const n=16;function step(s,c){let p=s<<1;for(let i=0;i<2;i++)p=p^((p>>>1)|(p>>>2));return ((s<<1)&15)|((p&1)^c)}
let move=(S,b)=>{let v=0;for(let i=0;i<16;i++)if((S>>i)&1)v|=1<<step(i,b);return v},rank=S=>S.toString(2).replace(/0/g,'').length;
let q=[65535],seen=new Set(q),edges=new Map();for(let k=0;k<q.length;k++){let S=q[k],a=[0,1].map(b=>move(S,b));edges.set(S,a);for(let v of a)if(rank(v)>=4&&!seen.has(v)){seen.add(v);q.push(v)}}let cost=new Map(q.map(S=>[S,0]));for(let i=0;i<=q.length;i++){let changed=false;for(let S of q){let v=Math.max(0,...edges.get(S).map((n,b)=>cost.has(n)?cost.get(n)+b:0));if(v>cost.get(S)){cost.set(S,v);changed=true}}if(!changed)break;if(i===q.length)throw Error('ones cycle');}
return {initialMaximumOnes:cost.get(65535),masks:q.map((S,i)=>[S,cost.get(S),...edges.get(S)])}}

function fourCycle(){
 const t=2,N=16;
 function trans(s,c){let z=s<<1;for(let j=0;j<t;j++)z=z^((z>>>1)|(z>>>2));return ((s<<1)&15)|((z&1)^c);}
 const mask=65535,seen=new Uint8Array(65536),finish=[],graph=Array.from({length:65536},()=>[]),inv=Array.from({length:65536},()=>[]),ids=[];
 for(let a=0;a<16;a++)for(let b=0;b<16;b++)for(let c=0;c<16;c++)for(let d=0;d<16;d++){if(new Set([a,b,c,d]).size<4)continue;
   let id=(a<<12)|(b<<8)|(c<<4)|d;ids.push(id);for(let v=0;v<2;v++){let bits=[a,b,c,d].map(s=>trans(s,v));if(new Set(bits).size<4)continue;let q=(bits[0]<<12)|(bits[1]<<8)|(bits[2]<<4)|bits[3];graph[id].push([q,v]);inv[q].push(id);}}
 for(let x of ids){if(seen[x])continue;seen[x]=1;let stack=[[x,0]];while(stack.length){let p=stack[stack.length-1];if(p[1]===graph[p[0]].length){finish.push(p[0]);stack.pop();continue;}let y=graph[p[0]][p[1]++][0];if(!seen[y]){seen[y]=1;stack.push([y,0])}}}
 const comp=new Int32Array(65536).fill(-1),counts=[];for(let i=finish.length-1;i>=0;i--){let x=finish[i];if(comp[x]>=0)continue;const cid=counts.length;let stack=[x],n=0;comp[x]=cid;while(stack.length){let v=stack.pop();n++;for(let y of inv[v])if(comp[y]<0){comp[y]=cid;stack.push(y)}}counts.push(n)}
 let examples=[];for(let x of ids){let rot=((x<<4)&mask)|(x>>12);if(comp[rot]!==comp[x])continue;let parents=new Int32Array(65536).fill(-1),letters=new Uint8Array(65536);let q=[x];parents[x]=x;for(let i=0;parents[rot]<0&&i<q.length;i++){for(let [u,c] of graph[q[i]])if(parents[u]<0){parents[u]=q[i];letters[u]=c;q.push(u)}}let word=[];for(let u=rot;u!==x;u=parents[u])word.push(letters[u]);word.reverse();examples.push({word:word.join(''),states:x.toString(16).padStart(4,'0'),scc:counts[comp[x]]});if(examples.length===6)break;}
 return {tupleCount:ids.length,largestScc:Math.max(...counts),supportsFour:examples.length>0,examples};
}
function shortFour(t,mMax){
 const n=4**t,mask=n-1,T=[[],[]];for(let x=0;x<n;x++){let p=x<<1;for(let j=0;j<t;j++)p^=(p>>>1)|(p>>>2);for(let b=0;b<2;b++)T[b].push(((x<<1)&mask)|((p&1)^b))}
 let layers=[{M:Array.from({length:n},(_,i)=>i),w:''}],seen=new Set([layers[0].M.join(',')]);for(let l=1;l<=mMax;l++){const nxt=[];for(let {M,w} of layers)for(let b=0;b<2;b++){const m=M.map(j=>T[b][j]);if(new Set(m).size<4)continue;let v=w+b;if(v.includes('1'))for(let i=0;i<n;i++){const j=m[i],k=m[j],h=m[k];if(m[h]===i&&k!==i)return {t,word:v,states:[i,j,k,h],visited:seen.size}}
 const key=m.join(',');if(!seen.has(key)){seen.add(key);nxt.push({M:m,w:v})}}
 if(!nxt.length)return {t,noFour:true,visited:seen.size};if(seen.size>100000)return {t,unresolved:l,visited:seen.size};layers=nxt;}return {t,noShort:mMax,visited:seen.size}}

console.log(JSON.stringify({masks:rankCert(),ordered:fourCycle(),three:shortFour(3,8)},null,2));