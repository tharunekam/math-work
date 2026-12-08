'use strict';
const {rankThreeObservers}=require('./five-circular-eight-three-observers.js');
function antipodalFifth(){const orig=rankThreeObservers(),one=new Map([[0,1]]),memo=new WeakMap();function cast(F){if(memo.has(F))return memo.get(F);const p=new Map();for(const [ip,t] of F){const [a,b,c]=orig.unpack(ip),k=(a+c)*256+b,v=(p.get(k)||0)+(c%2?-t:t);if(v)p.set(k,v);else p.delete(k);}memo.set(F,p);return p;}
 const rect=p=>{if(!p.size)return [];const terms=[...p].map(([i,v])=>{const a=Math.round(i/256);return [a,i-256*a,v];}),x=Math.min(...terms.map(q=>q[0])),y=Math.min(...terms.map(q=>q[1])),m=[];for(const [a,b,v] of terms){while(m.length<=b-y)m.push([]);while(m[b-y].length<=a-x)m[b-y].push(0n);m[b-y][a-x]=BigInt(v);}return m;},sub=(u,v)=>{const w=new Map(u);for(const [k,c] of v){const z=(w.get(k)||0)-c;if(z)w.set(k,z);else w.delete(k);}return w;},K={D:orig.H.map(cast),rect,sub};
 function build(w){const z=orig.build(w);return {r:cast(z.r1),off:cast(z.off),central:one,options:[[cast(z.r2)],z.extra.map(cast)]};}
 return {K,build,records:orig.records.map(word=>({word})),orders:[1,2,4]};}
module.exports={antipodalFifth};
if(require.main===module){const B=antipodalFifth(),{antipodalStep}=require('./five-circular-eight-antipodal-core.js');console.log(JSON.stringify(antipodalStep(B,Number(process.argv[2]))));}