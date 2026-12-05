import { strict as assert } from "node:assert";

function count(n,u,projective){const pack=(a,b,c,d)=>((a*n+b)*n+c)*n+d;const vec=x=>{const d=x%n;x=(x-d)/n;const c=x%n;x=(x-c)/n;const b=x%n;return[(x-b)/n,b,c,d]};const key=(a,b,c,d)=>{const k=pack(a,b,c,d);return projective?Math.min(k,pack((n-a)%n,(n-b)%n,(n-c)%n,(n-d)%n)):k};const next=x=>{const[a,b,c,d]=vec(x),ys=[key(b,(n-a)%n,d,(n-c)%n),key(a,(b+a)%n,c,(d+c)%n),key(a,(b+n-a)%n,c,(d+n-c)%n)];if(!projective)ys.push(key((n-b)%n,a,(n-d)%n,c));return ys};const start=key(1,0,0,1), dest=key(u,0,0,u), data=new Map([[start,[0,1n]]]),q=[start];let cap=Infinity;for(let i=0;i<q.length;i++){const x=q[i],[h,num]=data.get(x);if(h>=cap)break;for(const y of next(x)){const old=data.get(y);if(!old){data.set(y,[h+1,num]);q.push(y);if(y===dest)cap=h+1}else if(old[0]===h+1)old[1]+=num}}return {n,u,projective,distance:data.get(dest)[0],shortest_words:String(data.get(dest)[1])}}

const rows=[count(33,10,false),count(33,10,true),count(33,23,false)];
assert.deepEqual(rows.map(x=>[x.distance,x.shortest_words]),[[16,"64"],[16,"8"],[16,"64"]]);
console.log(JSON.stringify(rows,null,2));
