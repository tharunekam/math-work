function check(q,phi){
 const n=phi.length-1;
 function reduce(a){ a=Array.from(a);for(let i=a.length-1;i>=n;i--){const t=a[i]||0;for(let j=0;j<n;j++)a[i-n+j]=(a[i-n+j]||0)-t*phi[j];}return Array.from({length:n},(_,i)=>a[i]||0); }
 const one=reduce([1]),zero=reduce([]),add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]);
 function mul(a,b){const res=Array(2*n-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>res[i+j]+=x*y));return reduce(res);}
 const root=i=>{const a=Array(((i%q)+q)%q+1).fill(0);a[a.length-1]=1;return reduce(a);};
 const trace=i=>add(root(i),root(-i)),eq=(a,b)=>a.every((x,i)=>x===b[i]);
 if(!eq(mul(root(-1),root(1)),one))throw Error('unit root');
 const i=1,j=1-q/3,X=trace(i),Z=trace(j),t=add(X,Z),three=add(one,add(one,one));
 if(!eq(add(mul(X,X),add(mul(X,Z),mul(Z,Z))),three))throw Error('triad identity');
 const affine=x=>add(sub(one,mul(t,t)),mul(t,x));
 if(!eq(affine(X),trace(2*i))||!eq(affine(Z),trace(2*j)))throw Error('sharp count');
 const old=Array.from({length:(q-1)/2},(_,k)=>trace(k+1)),matched=[];
 for(let k=0;k<q;k++){const v=affine(trace(k)),l=old.findIndex(b=>eq(v,b));if(l>=0)matched.push({site:k,oldChord:l+1});}
 if(matched.length!==4||new Set(matched.map(m=>m.oldChord)).size!==2||eq(t,one)||eq(t,zero))throw Error('sharp fibre');
 return {q,observerCoefficients:t,matched};
}
const tests=[[9,[1,0,0,1,0,0,1]],[15,[1,-1,0,1,-1,1,0,-1,1]]];
const result=tests.map(([n,phi])=>check(n,phi));
console.log(JSON.stringify(result,null,2));
