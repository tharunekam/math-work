function verify(){
const N=2187,chart=Array.from({length:729},(_,i)=>3*i+1),pows=[1,3,9,27,81,243,729];
const digit=(x,j)=>Math.floor(x/pows[j])%3;
function third(x,y){let z=0;for(let j=0;j<7;j++)z+=((6-digit(x,j)-digit(y,j))%3)*pows[j];return z}
function T(x){let z=0;for(let j=0;j<7;j++)z+=((digit(x,j)+(j?digit(x,j-1):0))%3)*pows[j];return z}
const labels=new Int16Array(N).fill(-1),os=[];
for(const x of chart){if(labels[x]>=0)continue;const o=[];let y=x;do{o.push(y);labels[y]=os.length;y=T(y)}while(y!==x);if(o.length!==9)throw Error("orbit");os.push(o)}
if(os.length!==81)throw Error("orbit count");
const size=os.length,forbidden=new Uint8Array(size**3);
const idx=(a,b,c)=>a*size*size+b*size+c;
for(let i=0;i<chart.length;i++)for(let j=0;j<i;j++){const x=chart[i],y=chart[j],a=labels[x],b=labels[y],c=labels[third(x,y)];
for(const [u,v,w] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])forbidden[idx(u,v,w)]=1;}
const single=a=>!forbidden[idx(a,a,a)];
const pair=(a,b)=>!forbidden[idx(a,a,b)]&&!forbidden[idx(a,b,b)];
const counts=Array(13).fill(0);let max=0;const target=12;
function visit(chosen,cand){counts[chosen.length]++;max=Math.max(max,chosen.length);if(chosen.length===target)return true;for(let j=0;j<=cand.length-(target-chosen.length);j++){let x=cand[j];let next=cand.slice(j+1).filter(y=>pair(x,y)&&chosen.every(z=>!forbidden[idx(x,y,z)]));if(visit([...chosen,x],next))return true}return false}
const nodes=Array.from({length:size},(_,i)=>i).filter(single);
let ps=0,ts=0;for(let a=0;a<size;a++)for(let b=0;b<a;b++){if(!pair(a,b))continue;ps++;for(let c=0;c<b;c++)if(pair(a,c)&&pair(b,c)&&!forbidden[idx(a,b,c)])ts++}
const exists=visit([0],nodes.filter(i=>i!==0&&pair(0,i)));
if(exists||nodes.length!==81||ps!==2916||ts!==54837)throw Error("unexpected result");
return {orbits:size,singles:nodes.length,pairs:ps,triples:ts,target,root:0,exists,counts,maxReached:max}
}
console.log(JSON.stringify(verify(),null,2));
