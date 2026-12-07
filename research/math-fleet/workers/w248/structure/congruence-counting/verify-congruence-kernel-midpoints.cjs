'use strict';
const cp=require('node:child_process');
function literal(n,cap){
 const mod=x=>(x%n+n)%n,key=M=>{const v=M.map(mod),s=v.map(x=>mod(-x));return v.join(',')<s.join(',')?v.join(','):s.join(',');};
 const I=[1,0,0,1],D=new Map([[key(I),0]]);let q=[I];
 for(let r=1;r<=cap;r++){const next=[];for(const [a,b,c,d] of q)for(const M of [[b,-a,d,-c],[a,a+b,c,c+d],[a,b-a,c,d-c]]){
  const k=key(M);if(!D.has(k)){D.set(k,r);next.push(M.map(mod));}
 }q=next;}return {distance:m=>D.get(key(m))??null,size:D.size};
}

function check(bin){const out=[];
 for(const [n,m,c] of [[12,3,8],[15,5,9],[16,4,10],[18,9,11],[20,4,10],[21,7,8],[25,5,10],[27,9,12],[30,5,10],[30,6,12],[30,10,11],[35,7,11]]){
 const z=JSON.parse(cp.execFileSync(bin,[n,m,c,1].map(String),{encoding:'utf8'})),g=literal(n,c),hist=Array(c+2).fill(0);
 for(const [a,b,f,d,k] of z.points){const actual=g.distance([a,b,f,d])??c+1;if(actual!==k)throw Error('incorrect signed central quotient '+[n,m,a,b,f,d]);hist[k]++;}
 if(hist.join()!==z.histogram.join()||z.points.length!==z.kernelSize)throw Error('size');
 out.push({n,m,c,points:z.kernelSize,beyond:hist[c+1]});
 }return out;}
if(require.main===module)console.log(JSON.stringify(check(process.argv[2]||'./kernel-midpoints')));module.exports={check};
