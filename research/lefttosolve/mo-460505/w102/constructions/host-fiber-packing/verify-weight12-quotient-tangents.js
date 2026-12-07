// Independent physical line construction by homogeneous linear normals.
const assert=require('node:assert/strict');
const V=[];
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if([a,b,c].find(v=>v!==0)===1)V.push([a,b,c]);
const L=V.map(n=>V.map((p,i)=>n.reduce((s,v,j)=>s+v*p[j],0)%3===0?i:-1).filter(x=>x>=0));
assert.equal(V.length,13);assert.equal(L.length,13);assert(L.every(l=>l.length===4));
let quadrangles=0;
for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)for(let d=c+1;d<13;d++){
 const Q=[a,b,c,d];const counts=L.map(l=>l.filter(p=>Q.includes(p)).length);
 if(counts.some(x=>x>2))continue;
 const tangents=L.filter((_,i)=>counts[i]===1);
 assert.equal(tangents.length,4);
 for(const p of Q)assert.equal(tangents.filter(l=>l.includes(p)).length,1);
 const outside=V.map((_,i)=>i).filter(i=>!Q.includes(i));
 const profile=outside.map(i=>tangents.filter(l=>l.includes(i)).length).sort((a,b)=>a-b);
 assert.deepEqual(profile,[0,0,0,2,2,2,2,2,2]);
 const meets=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const x=tangents[i].filter(p=>tangents[j].includes(p));assert.equal(x.length,1);meets.push(x[0]);}
 assert.equal(new Set(meets).size,6);quadrangles++;
}
assert.equal(quadrangles,234);console.log('quadrangles',quadrangles);
let local=0;
for(let a=0;a<=2;a++)for(let b=a;b<=2;b++)for(let c=b;c<=2;c++)for(let d=c;d<=2;d++)if(c+d<=2){assert(a+b+c+d<=4);if(d===2)assert(a+b+c===0);let z=[a,b,c,d],n=24;for(let v=0;v<3;v++){let m=z.filter(x=>x===v).length;for(let k=1;k<=m;k++)n/=k;}local+=n;}
assert.equal(local,20);console.log('ordered local profiles',local);
for(let o=0;o<=96;o+=2){
 let best=-1,e=[];
 for(let u=0;u<=24;u++)for(let s=9*u;s<=288-3*u;s++){
  if(s+u<o||(288-s-3*u)%2!==0)continue;
  const t=(288-s-3*u)/2,b=t+3*u;
  if(b>best){best=b;e=[];}if(b===best)e.push([s,t,u]);
 }
 let deficit=Infinity;for(let u=0;u<=24;u++)deficit=Math.min(deficit,Math.max(3*u,o/2-2*u));
 assert.equal(best,144-deficit);
 if([0,24,28,32].includes(o))console.log('odd',o,'max',best,'equality',JSON.stringify(e));
}
let hist=0;
for(let d0=0;d0<=216;d0++)for(let d1=0;d1<=216-d0;d1++){
 let d3=2*d0+d1-216;if(d3<0)continue; // d1+2*d2+3*d3=216, sum=216 gives d3=2*d0+d1-216? derive below
 // Correct elimination: subtract 2*(sum) from diagonal moment: -2*d0-d1+d3=-216.
 let d2=216-d0-d1-d3;if(d2<0)continue;
 assert.equal(d1+2*d2+3*d3,216);assert.equal(3*d0+d1,432-d1-d2);hist++;
}
assert.equal(hist,3997);console.log('diagonal profiles',hist);
