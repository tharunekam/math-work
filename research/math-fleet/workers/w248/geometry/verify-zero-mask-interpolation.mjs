function compute(){
const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
function reduced(a,b){if(!b)return "1/0";const d=gcd(a,b)*(b<0?-1:1);return (a/d)+"/"+(b/d);}
const extended=(p,g)=>{const[a,b]=p.split('/').map(Number);if(g===0)return p;if(g===1)return reduced(-b,a);return reduced(a+(g===2?b:-b),b);};
const step=S=>[...new Set([...S,...S.flatMap(x=>[1,2,3].map(g=>extended(x,g)))])];
const points=step(step(step(step(['1/0','0/1'])))).map(s=>s.split('/').map(Number));
let lcm=1n,max=0,frames=0,counts=new Map();
const gc=(a,b)=>b===0n?a:gc(b,a%b);
function minor(a,b,c,i){const v=[0,1,2,3].filter(j=>j!==i),[p,q,r]=v;return a[p]*(b[q]*c[r]-b[r]*c[q])-a[q]*(b[p]*c[r]-b[r]*c[p])+a[r]*(b[p]*c[q]-b[q]*c[p]);}
function linear(x,y){return [x[0]*y[1],x[1]*y[1],-x[0]*y[0],-x[1]*y[0]];}
for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let i=0;i<points.length;i++)if(i!==a)for(let j=i+1;j<points.length;j++)if(j!==a)
 for(let k=0;k<points.length;k++)if(k!==b)for(let l=0;l<points.length;l++)if(l!==b&&l!==k){
 const L=[linear(points[a],points[b]),linear(points[i],points[k]),linear(points[j],points[l])];let ms=[0,1,2,3].map(v=>Math.abs(minor(...L,v))),d=ms.reduce((u,v)=>gcd(u,v),0);if(!d)throw Error('rank');let co=BigInt(d);lcm=lcm*co/gc(lcm,co);max=Math.max(max,d);frames++;counts.set(d,1+(counts.get(d)??0));}
const orders=[];for(let d=2;d<=max;d++)if([...counts.keys()].some(v=>v%d===0))orders.push(d);
return {frames,largest:max,lcm:String(lcm),multiplicities:[...counts].sort((a,b)=>a[0]-b[0]),nontrivialOrders:orders};

}
const r=compute();if(r.frames!==88200||r.largest!==132||r.lcm!=='51891840'||r.nontrivialOrders.length!==41)throw Error('frame census');console.log(JSON.stringify(r,null,2));
