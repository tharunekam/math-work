function replay(){
 const assert=(x)=>{if(!x)throw Error("anchored profile replay failed")};
 let configurations=0,coordinates=0,distances=0,comparisons=0,zeroLabels=0,negativeScales=0;
 for(const D of [2n,3n,5n,7n,11n,13n])for(let seed=0;seed<60;seed++)for(const embedding of [1n,-1n]){
 const add=([a,b,d],[u,v,w])=>[a*w+u*d,b*w+v*d,d*w];
 const sub=(x,[u,v,w])=>add(x,[-u,-v,w]);
 const mul=([a,b,d],[u,v,w])=>[a*u+D*b*v,a*v+b*u,d*w];
 const sign=([a,b,d])=>{b*=embedding;if(d<0n){a=-a;b=-b;}const s=x=>x<0n?-1:x>0n?1:0;if(a===0n)return s(b);if(b===0n||s(a)===s(b))return s(a);return a*a>D*b*b?s(a):s(b);};
 const p=Array.from({length:5},(_,i)=>Array.from({length:2},(_,k)=>{
 let a=BigInt(((seed+3)*(i+2)*(k+3)+i*i*7)%23-11),b=BigInt(((seed+7)*(i+3)*(k+5)+k*i*3)%19-9),d=BigInt(1+((seed+1)*(i+1)*(k+2))%11);if((seed+i+k)%3===0)d=-d;return [a,b,d];}));
 if(seed%7===0)p[4]=p[0].map(x=>x.slice());
 const c=p.flat().reduce((v,x)=>v*x[2],1n);
 if(c<0n)negativeScales++;
 const q=p.map(row=>row.map(([a,b,d])=>[a*(c/d),b*(c/d),1n]));
 const anchor=seed%5;
 const z=q.map(row=>row.map((x,k)=>sub(x,q[anchor][k])));
 for(let i=0;i<5;i++)for(let k=0;k<2;k++){
 const t=z[i][k], [a,b,d]=t;assert(d===1n);
 const value=add(sub(mul(t,t),mul([2n*a,0n,1n],t)),[a*a-D*b*b,0n,1n]);assert(sign(value)===0);
 assert(sign(sub(t,mul([c,0n,1n],sub(p[i][k],p[anchor][k]))))===0);if(i===anchor)assert(sign(t)===0);coordinates++;}
 const sq=(x,y)=>{const u=sub(x[0],y[0]),v=sub(x[1],y[1]);return add(mul(u,u),mul(v,v));};
 const pairs=(r)=>r.flatMap(x=>r.map(y=>sq(x,y)));
 const old=pairs(p),next=pairs(z);
 for(let i=0;i<old.length;i++){assert(next[i][2]===1n);assert(sign(sub(next[i],mul([c*c,0n,1n],old[i])))===0);assert((sign(old[i])===0)===(sign(next[i])===0));if(sign(old[i])===0)zeroLabels++;distances++;
 for(let j=0;j<old.length;j++){assert(sign(sub(old[i],old[j]))===sign(sub(next[i],next[j])));comparisons++;}}
 configurations++;
 }
 return {configurations,coordinates,distances,comparisons,zeroLabels,negativeScales,failures:0};
}
console.log(JSON.stringify(replay()));
