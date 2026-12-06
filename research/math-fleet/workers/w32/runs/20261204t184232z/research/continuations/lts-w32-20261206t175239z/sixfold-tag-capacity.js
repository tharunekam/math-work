// Two independent closed neighborhood enumerations for the normalized orbit tag graph.
function perms(a){return a.length===0?[[]]:a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(y=>[x,...y]));}
const ps=perms([1,2,3,4,5]),rows=new Map();
for(let i=0;i<120;i++)for(let j=0;j<120;j++){let code=0;for(let k=4;k>=0;k--)code=6*code+(ps[i][k]-ps[j][k]+6)%6;rows.set(code,(rows.get(code)||0n)|(1n<<BigInt(i)))}
function pc(a){let n=0;while(a){a&=a-1n;n++}return n}
let list=[...rows].filter(([a])=>a!==0).map(([a,b])=>[a,b,pc(b)]),full=(1n<<120n)-1n,threshold=5,stack=[full],seen=new Set(stack),best=0,example=null,bySize={},maxOwners={};
while(stack.length){const s=stack.pop(),k=pc(s);let owners=[0];for(const [a,b,n] of list){if(n<threshold)continue;let v=s&b;if(v===s){owners.push(a);continue}if(!seen.has(v)&&pc(v)>=threshold){seen.add(v);stack.push(v)}}
maxOwners[k]=Math.max(maxOwners[k]||0,owners.length);let z=Math.min(k,owners.length);bySize[k]=(bySize[k]||0)+1;if(z>best){best=z;example={A:owners,B:ps.filter((_,i)=>(s>>BigInt(i))&1n),sizes:[owners.length,k]}}}
let maxTriple=0;for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++)maxTriple=Math.max(maxTriple,pc(list[i][1]&list[j][1]));
console.log(JSON.stringify({threshold,visited:seen.size,best,example,bySize,maxOwners,maxTriple},null,2));
// Second representation, direct subtraction rather than permutation-pair difference histogram.
const qs=[];for(let a=1;a<6;a++)for(let b=1;b<6;b++)for(let c=1;c<6;c++)for(let d=1;d<6;d++)for(let e=1;e<6;e++)if(new Set([a,b,c,d,e]).size===5)qs.push([0,a,b,c,d,e]);
function decode(code){let t=[0];for(let i=0;i<5;i++){t.push(code%6);code=Math.floor(code/6)}return t}
const rows2=[];for(let code=1;code<7776;code++){const a=decode(code),adj=[];for(let i=0;i<qs.length;i++)if(new Set(qs[i].map((p,j)=>(p-a[j]+6)%6)).size===6)adj.push(i);if(adj.length>=7)rows2.push({code,adj:new Set(adj)})}
const init=Array.from({length:120},(_,i)=>i),seen2=new Set([init.join(",")]),queue=[init],hist={},maxOwners2={};let best2=0,intersections=0;
for(let q=0;q<queue.length;q++){let s=queue[q],owners=1;for(const {adj} of rows2){const t=s.filter(i=>adj.has(i));intersections++;if(t.length===s.length){owners++;continue}if(t.length<7)continue;const key=t.join(",");if(!seen2.has(key)){seen2.add(key);queue.push(t)}}hist[s.length]=(hist[s.length]||0)+1;maxOwners2[s.length]=Math.max(maxOwners2[s.length]||0,owners);best2=Math.max(best2,Math.min(owners,s.length));}
let A=[0,6208,7758,31,6213,7774].map(decode),B=qs.filter(p=>p[1]===5&&p[2]===4);
for(const a of A)for(const b of B)if(new Set(b.map((x,i)=>(x-a[i]+6)%6)).size!==6)throw Error("bad witness");
console.log(JSON.stringify({rows:rows2.length,visited:queue.length,hist,maxOwners2,best:best2,intersections,A,B},null,2));
