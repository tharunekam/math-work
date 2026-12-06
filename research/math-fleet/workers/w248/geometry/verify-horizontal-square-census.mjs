import fs from "node:fs";
const walk=function cylinderWalk(n){
 const mod=x=>(x%n+n)%n;
 function eg(a,b){if(!b)return[a,1,0];const [g,x,y]=eg(b,a%b);return [g,y,x-Math.floor(a/b)*y]}
 const ranks=new Int32Array(n*n).fill(-1), cols=[];
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const[g,x,y]=eg(a,c),[d,s]=eg(g,n);if(d!==1)continue;ranks[a*n+c]=cols.length;cols.push([a,c,mod(x*s),mod(y*s)])}
 const size=cols.length*n, rot=new Uint32Array(size), ir=new Uint32Array(size),J=new Int32Array(cols.length);
 for(let i=0;i<cols.length;i++){const[a,c,u,v]=cols[i];J[i]=ranks[mod(-c)*n+a];for(let k=0;k<n;k++){const b=mod(k*a-v),d=mod(k*c+u),j=ranks[b*n+d],[,,w,z]=cols[j],t=j*n+mod(-w*a-z*c);rot[i*n+k]=t;ir[t]=i*n+k}}
 const d=new Uint8Array(size),Q=new Uint32Array(size),id=ranks[n]*n;Q[0]=id;d[id]=1;let len=1,D=0;for(let i=0;i<len;i++){const g=Q[i],k=g%n,h=d[g]+1;for(const z of [k===0?g+n-1:g-1,k===n-1?g-n+1:g+1,rot[g],ir[g]])if(!d[z]){d[z]=h;Q[len++]=z;D=Math.max(D,h-1)}}if(len!==size)throw Error("reach "+n);
 const sq=Array(D+1).fill(0),left=Array(D+1).fill(0),top=[];for(let i=0;i<cols.length;i++){const[a,c,u,v]=cols[i],j=J[i],[,,w,z]=cols[j];for(let k=0;k<n;k++){const g=i*n+k,h=d[g],b=mod(k*a-v),dd=mod(k*c+u),t=mod(-w*dd+z*b),sg=j*n+t;if(d[sg]!==h)continue;left[h-1]++;if(d[i*n+(k+1)%n]===h&&d[j*n+(t+1)%n]===h){sq[h-1]++;if(h===D+1&&top.length<2)top.push([a,b,c,dd])}}}return {n,D,sq,left,top}};
const rows=JSON.parse(fs.readFileSync(new URL("horizontal-square-census-odd-3-99.json",import.meta.url),"utf8"));
for(const r of rows)if(JSON.stringify(walk(r.n))!==JSON.stringify(r))throw Error("square census "+r.n);
console.log("Original monochromatic square census passed at all 49 odd levels.");
