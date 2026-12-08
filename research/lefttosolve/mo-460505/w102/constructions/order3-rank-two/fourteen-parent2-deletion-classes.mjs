function deletionClasses(){
 const F=x=>(x%3+3)%3;
 const v2=n=>[Math.floor(n/3),n%3];
 const mat=n=>[Math.floor(n/27),Math.floor(n/9)%3,Math.floor(n/3)%3,n%3];
 const mul=(M,v)=>[F(M[0]*v[0]+M[1]*v[1]),F(M[2]*v[0]+M[3]*v[1])];
 const add=(v,w)=>v.map((x,i)=>F(x+w[i]));
 const muls=(s,v)=>v.map(x=>F(s*x));
 const enc=v=>v.reduce((x,y)=>3*x+F(y),0);
 const canon=v=>Math.min(enc(v),enc(muls(2,v)));
 const ts=[[0,1],[1,0],[1,1],[1,2]];
 const Q=[1,4,10,13], masks=[3154449,2753569,67117312,16781440];
 const labels=[]; for(let i=0;i<4;i++)for(let k=0;k<27;k++)if(masks[i]&(1<<k))labels.push([i,k]);
 if(labels.length!==18)throw Error("size");
 const orbit=([i,k])=>{const t=ts[i],c=v2(k%9),j=[F(-Math.floor(k/9)*t[1]),F(Math.floor(k/9)*t[0])];return [0,1,2].map(n=>canon([...add(c,add(muls(n,j),muls(n*(n-1)/2,t))),0,...add(j,muls(n,t)),...t]));};
 const own=new Map();labels.forEach((l,i)=>orbit(l).forEach(p=>own.set(p,i)));
 const Ms=[];for(let n=0;n<81;n++){const M=mat(n);if(!F(M[0]*M[3]-M[1]*M[2]))continue;let ok=false;for(let u=0;u<9;u++)for(let s=1;s<3;s++)if(Q.every(q=>{const z=q%3,a=v2(Math.floor(q/3));return Q.includes(canon([...add(mul(M,a),muls(z,v2(u))),F(s*z)]));}))ok=true;if(ok)Ms.push(M);}
 const perms=new Map();
 for(const M of Ms)for(let p=0;p<81;p++)for(let r=0;r<81;r++){
   const P=mat(p),R=mat(r),perm=[];
   for(const [i,k] of labels){const t=ts[i],c=v2(k%9),j=[F(-Math.floor(k/9)*t[1]),F(Math.floor(k/9)*t[0])];const x=canon([...add(mul(M,c),add(mul(P,j),mul(R,t))),0,...add(mul(M,j),mul(P,t)),...mul(M,t)]);const y=own.get(x);if(y===undefined)break;perm.push(y);}
   if(perm.length===18){if(new Set(perm).size!==18)throw Error("not perm");perms.set(perm.join(","),perm);}
 }
 const all=[];for(let a=0;a<18;a++)for(let b=a+1;b<18;b++)for(let c=b+1;c<18;c++)for(let d=c+1;d<18;d++)all.push((1<<a)|(1<<b)|(1<<c)|(1<<d));
 const todo=new Set(all),classes=[];for(const n of all){if(!todo.has(n))continue;const images=new Set();for(const perm of perms.values()){let m=0;for(let i=0;i<18;i++)if(n&(1<<i))m|=1<<perm[i];images.add(m);}if(!images.has(n))throw Error("missing id");for(const x of images){if(!todo.delete(x))throw Error("orbit overlap");}classes.push({rep:n,size:images.size});}
 if(todo.size)throw Error("uncovered");
 return {Q,masks,labels,M_count:Ms.length,perms:perms.size,classes};
}
console.log(JSON.stringify(deletionClasses()));
