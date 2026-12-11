function audit(){
let counts={labelTriples:0,labelQuads:0,refinedCrossCases:0,nonstarPairs:0,triangles:0,paths:0,diagRows:0,crossRows:0,orientationSplits:0,traceBounds:0};
const assert=(x,m)=>{if(!x)throw Error(m)};
const choose=(arr,k)=>{const out=[];function rec(start,cur){if(cur.length===k){out.push(cur.slice());return}for(let i=start;i<=arr.length-(k-cur.length);i++){cur.push(arr[i]);rec(i+1,cur);cur.pop()}}rec(0,[]);return out};
const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
for(let n=4;n<=8;n++){const pairs=choose(Array.from({length:n},(_,i)=>1<<i),2).map(([x,y])=>x|y);
for(const k of [3,4])for(const P of choose(pairs,k)){
counts[k===3?"labelTriples":"labelQuads"]++;
const hits=pairs.filter(q=>P.every(p=>p&q));
if(hits.length<3)continue;
const common=P.reduce((a,b)=>a&b);
if(k===4||hits.length>=4){counts.refinedCrossCases++;assert(common&&hits.every(q=>q&common),"refinement");continue}
if(hits.length===3){const Q=hits;if(common&&Q.every(q=>q&common))continue;
counts.nonstarPairs++;
const up=P.reduce((a,b)=>a|b),uq=Q.reduce((a,b)=>a|b);
assert(up===uq,"same universe");
for(let b=1;b<(1<<n);b*=2)assert(P.filter(p=>p&b).length===Q.filter(q=>q&b).length,"same multiplicities");
if(pop(up)===3)counts.triangles++;else{assert(pop(up)===4,"path");counts.paths++}
}
}}
function tuples(n,values,callback,a=[]){if(a.length===n){callback(a);return}for(const x of values){a.push(x);tuples(n,values,callback,a);a.pop()}}
const sum=a=>a.reduce((s,x)=>s+x,0),sq=a=>sum(a.map(x=>x*x));
tuples(8,[-2,-1,0,1,2],r=>{if(r[0]<=0&&r[0]%2===0&&sum(r)===2&&sq(r)<=6){counts.diagRows++;assert(r[0]===0,"diagonal")}});
tuples(4,[-3,-2,-1,0,1,2,3],r=>{if(sum(r)===-2){counts.crossRows++;assert(sq(r)>=2,"cross norm")}});
for(const twos of choose([0,1,2,3,4,5,6,7],4))for(const positives of choose([0,1,2,3,4,5,6,7],4)){const u=[],v=[];for(let i=0;i<8;i++){const sig=positives.includes(i)?1:-1;const t=twos.includes(i)?2:1;u.push(sig*t);v.push(sig*(3-t))}const dot=sum(u.map((x,i)=>x*v[i]));assert(sq(u)===20&&sq(v)===20&&dot===16,"moments");const norm=26+26-2*16;assert(7*norm-2*100===-60,"negative energy");counts.orientationSplits++}
for(let x=-12;x<=12;x++)for(let y=-36;y<=36;y++)if(x-y===-48){counts.traceBounds++;assert(x===-12&&y===36,"trace equality")}
return counts;
}
console.log(JSON.stringify(audit(),null,2));
