'use strict';
const M=require('./one-fresh-surfaces.js'),norm=(x,y)=>x*x+x*y+y*y;
function inputs(a){a=BigInt(a);return {a,pins:[[0n,0n],[1n,0n],[a,0n],[0n,1n],[0n,a]],old:[1n,a*a,(a-1n)*(a-1n),a*a-a+1n],vectors:[[1n,0n],[a,0n],[a-1n,0n],[a,-1n]]};}
function circle(z,i,j,p,q){p=BigInt(p);q=BigInt(q);const D=norm(p,q),U=p*p-q*q,V=2n*p*q+q*q,[s,t]=z.vectors[j],[x,y]=z.pins[i];return [D*x+s*U-t*V,D*y+s*V+t*U+t*V,D];}
function bisector(z,i,j,lambda){const [x,y]=z.pins[i],[w,v]=z.pins[j],dx=x-w,dy=y-v,m=BigInt(lambda);return [x+w+2n*m*(dx+2n*dy),y+v-2n*m*(2n*dx+dy),2n];}
function triples(z,pt,skip){const [U,V,D]=pt,den=D*D,old=z.old.map(t=>den*t),L=[...old,...z.pins.map(([x,y])=>norm(U-D*x,V-D*y)).filter((_,i)=>i!==skip)],colors=new Set(L),out=[];
 for(let r=0;r<8;r++){const t=L[r],m=t+den,f=(1n-z.a)*t+den*z.a*(z.a-1n),arms=[];for(let i=0;i<8;i++)if(colors.has(z.a*L[i]+f))arms.push([i,m-L[i]]);for(const [i,X]of arms)for(const [j,Y]of arms)if(X*X+Y*Y-X*Y===3n*den*t)out.push(64*r+8*i+j);}
 return out;}
function fixedCases(){const samples=[[3,2,3],[4,3,7],[-2,4,7]],rows=[];for(let i=0;i<5;i++){for(let j=0;j<4;j++){let r=null;for(const [a,p,q]of samples){const z=inputs(a),next=triples(z,circle(z,i,j,p,q),i);r=r===null?next:r.filter(t=>next.includes(t));}rows.push({circle:[i,j],survivors:r});}
 for(let j=0;j<i;j++){let r=null;for(const [a,p]of samples){const z=inputs(a),next=triples(z,bisector(z,i,j,p),i);r=r===null?next:r.filter(t=>next.includes(t));}rows.push({bisector:[i,j],survivors:r});}}
 return {samples,rows,maximum:Math.max(...rows.map(q=>q.survivors.length))};}
function symmetric(){const samples=[[3,5],[4,7],[-2,8]],rows=[];for(const [A,S]of samples){const z=inputs(A),a=z.a,s=BigInt(S),r=3n*s*s,known=[...z.old,r,r+1n-3n*s,r+a*a-3n*a*s].map(v=>2n*v);if(new Set(known).size!==7)throw Error('seven distinct published spokes required');
 const g=M.data(a,a,2,1,2,known),valid=[];for(let k=0;k<32768;k++){let h=k;const w=[];for(let j=0;j<5;j++){w.push(h%8);h=Math.floor(h/8);}if(M.solve(g,w))valid.push(k);}rows.push(valid);}
 const survivors=rows[0].filter(k=>rows.every(q=>q.includes(k)));return {samples,wordCounts:rows.map(v=>v.length),survivors};}
function compatibility(z){const packs=[];for(const [A,S]of z.samples){const g=inputs(A),a=g.a,s=BigInt(S),r=3n*s*s,known=[...g.old,r,r+1n-3n*s,r+a*a-3n*a*s].map(v=>2n*v),t=M.data(a,a,2,1,2,known),buckets=new Map();let universal=0;function gcd(x,y){return y?gcd(y,x%y):x<0n?-x:x;}
 for(const k of z.survivors){let x=k;const w=[];for(let j=0;j<5;j++){w.push(x%8);x=Math.floor(x/8);}const v=M.solve(t,w);if(v.fresh===undefined){universal++;continue;}const div=gcd(v.fresh,v.h)*(v.h<0n?-1n:1n),key=[v.fresh/div,v.h/div].join('/');buckets.set(key,(buckets.get(key)||0)+1);}packs.push({A,S,universal,largestFixed:Math.max(...buckets.values()),capacity:universal+Math.max(...buckets.values())});}
 return packs;}
module.exports={fixedCases,symmetric,compatibility};
