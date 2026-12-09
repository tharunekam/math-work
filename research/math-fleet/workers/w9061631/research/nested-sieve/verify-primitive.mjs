function primitiveAudit(maxN=997) {
 const cop=(a,b)=>b?cop(b,a%b):a,divs=n=>{let v=[];for(let d=1;d*d<=n;d++)if(n%d===0){v.push(d);if(d*d!==n)v.push(n/d)}return v};
 let count={primitiveWindows:0,pairs:0,firstForward:0,secondForward:0,typeIReverse:0,rawUnboundedExcess:0};
 const small=new Map();for(let n=1;n<=maxN;n++)for(let x=Math.floor(n/5)+1;5*x<=3*n;x++)if(cop(x,n)===1){count.primitiveWindows++;let f=5*x-n,ds=divs(x);for(let a of ds)for(let b of ds){count.pairs++;let g=cop(a,b),u=a/g,v=b/g,t=x/(u*v);if(!Number.isInteger(t)||cop(u,v)!==1||cop(g,f)!==1)throw Error("invalid primitive reduction");if((a+b)%f===0){let r=(u+v)/f;if(!Number.isInteger(r)||r<=0||(5*r*u*t-1)*v!==r*n+u)throw Error("Vaughan failure");count.firstForward++}if((a+n*b)%f===0){if(f>2*n||cop(n,f)!==1||(5*v*v*t+1)%f!==0||(n+f)!==5*v*t*u)throw Error("Type-I normalization failure");count.secondForward++}}}
 for(let A=1;A<=128;A++)for(let D=1;D<=128;D++)for(const F of divs(5*A*A*D+1)){let M=5*A*D,start=(M-F%M)%M;if(!start)start=M;for(let n=start;n<=maxN;n+=M){if(F>2*n){count.rawUnboundedExcess++;continue}let u=(n+F)/M,x=A*D*u;if(!(n<5*x&&5*x<=3*n&&x%u===0&&x%A===0&&(u+n*A)%F===0&&F===5*x-n))throw Error("Type-I reverse failure");count.typeIReverse++}}
 for(const p of [2,3,5]){let branch=[false,false];for(let x=Math.floor(p/5)+1;5*x<=3*p;x++)for(let a of divs(x))for(let b of divs(x)){branch[0]||=(a+b)%(5*x-p)===0;branch[1]||=(a+p*b)%(5*x-p)===0}small.set(p,branch);}
 return {maxN,maxA:128,maxD:128,counts:count,smallPrimeBranches:Object.fromEntries(small)}
}
console.log(JSON.stringify(primitiveAudit(),null,2));
